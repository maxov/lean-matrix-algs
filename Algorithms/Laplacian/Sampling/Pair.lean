import Algorithms.Laplacian.Sampling.Lookup
import Algorithms.Machine.Randomness.Online.Tally
import Algorithms.Foundations.Probability.Batch

/-! One weighted and one uniform endpoint. Write both indices into the
two length-prefixed arrays consumed by the existing clique emitter. -/
namespace GraphAlgorithms.Quantile.Machine.Bucket.Online
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online GraphAlgorithms.Elim
noncomputable section
variable {n p pc H B u q : ℕ} {s : RAMLib.Online.Source} {x y z : D} {v : Vec n}
    {j : ℕ} {t : Tape n} {δ : ℝ}

structure Range (s : RAMLib.Online.Source) (n : ℕ) (δ : ℝ) : Prop where
  room : Weighted.Room s n
  size : 2*n ≤ 2^s.bits
  product : 2^s.bits*n < 2^s.width
  loss : Weighted.loss s n ≤ δ
  uniform : n/(↑(2^s.bits:ℕ):ℝ) ≤ δ

abbrev leftPtr (p n : ℕ) := p+n+1
abbrev rightPtr (p n : ℕ) := p+n+1+n+1
abbrev Saved (i : Reg) := Preserved i ∧ i ≠ 17

structure Buffers (s : RAMLib.Online.Source) (p : ℕ) (v : Vec n) (x : D) (j : ℕ)
    (t : Tape n) (y : D) : Prop extends Bounds y n where
  zero : y.regs 0 = .inl 0
  idx : y.regs 3 = .inl j
  dst : y.regs 4 = .inl (rightPtr p n)
  radix : y.regs 5 = .inl (2^s.bits)
  ptr : y.regs 6 = .inl p
  total : y.regs 7 = .inr (cum v n)
  keys : Holds y p (cdf v)
  table : Table v (base p n) y
  room : p+4*n+3 < 2^s.width
  pos : ∀ i, 0 < v i
  header₁ : y.mem (p+n) = .inl n
  header₂ : y.mem (p+n+1+n) = .inl n
  left : ∀ i : Fin n, i.val < j → y.mem (leftPtr p n+i.val) = .inl (t i).1.val
  right : ∀ i : Fin n, i.val < j → y.mem (rightPtr p n+i.val) = .inl (t i).2.val
  saved : ∀ i, Saved i → y.regs i = x.regs i
  outside : Outside x y p (4*n+3)

theorem Buffers.keep (h : Buffers s p v x j t y) (f : Weighted.Scratch y z) :
    Buffers s p v x j t z := by
  refine ⟨⟨(f.reg 1 (by decide)).trans h.one,(f.reg 2 (by decide)).trans h.len⟩,
    (f.reg 0 (by decide)).trans h.zero,(f.reg 3 (by decide)).trans h.idx,
    (f.reg 4 (by decide)).trans h.dst,(f.reg 5 (by decide)).trans h.radix,
    (f.reg 6 (by decide)).trans h.ptr,(f.reg 7 (by decide)).trans h.total,?_,?_,
    h.room,h.pos,?_,?_,?_,?_,?_,?_⟩
  · exact fun i => (congrFun f.mem_eq _).trans (h.keys i)
  · exact fun i hi => (congrFun f.mem_eq _).trans (h.table i hi)
  · rw [f.mem_eq,h.header₁]
  · rw [f.mem_eq,h.header₂]
  · exact fun i hi => (congrFun f.mem_eq _).trans (h.left i hi)
  · exact fun i hi => (congrFun f.mem_eq _).trans (h.right i hi)
  · intro i hi
    exact (f.reg i ((show ∀ i : Reg, Saved i → i ∉ ({8,9,10,11,12,13,14,17} : Set Reg)
      by decide) i hi)).trans (h.saved i hi)
  exact fun i hi => (congrFun f.mem_eq _).trans (h.outside i hi)

theorem Buffers.index (h : Buffers s p v x j t y) (hn : 0 < n) (range : Range s n δ) :
    Index s p v y := by
  have fit := h.room
  exact ⟨⟨fun i => (h.pos i).le,CliqueSample.total_pos v hn h.pos,h.one,h.len,h.radix,h.ptr,
    by have ht := h.total; rw [last] at ht; exact ht,h.keys,by omega⟩,h.zero,h.pos,h.table,h.room,range.product⟩

def save : Block :=
  .seq (.op (.alu .wordAdd 9 ![6,2])) <| .seq (.op (.alu .wordAdd 9 ![9,1])) <|
  .seq (storeAt 14 10 9 3) <| .seq (storeAt 8 10 4 3) (.op (.alu .wordAdd 3 ![3,1]))

theorem save_spec (i : Fin n) (a b : Fin n) (h : Buffers s p v x i.val t y)
    (l : y.regs 14 = .inl a.val) (r : y.regs 8 = .inl b.val) :
    ∃ z, Exec s.width save y z 7 ∧ Buffers s p v x (i.val+1) (Function.update t i (a,b)) z := by
  let L := leftPtr p n
  let R := rightPtr p n
  have eL : L = p+n+1 := rfl
  have eR : R = p+n+1+n+1 := rfl
  have room := h.room
  let m := (y.set 9 (.inl (p+n))).set 9 (.inl L)
  let d := (m.set 10 (.inl (L+i.val))).write (L+i.val) (.inl a.val)
  let e := (d.set 10 (.inl (R+i.val))).write (R+i.val) (.inl b.val)
  let z := e.set 3 (.inl (i.val+1))
  have left := exec_storeWordAt (s := m) (src := 14) (tmp := 10) (base := 9)
    (a := L) (index := 3) (i := i.val) (j := a.val) rfl h.idx
    (by omega : L+i.val < 2^s.width) (by decide) l (by omega)
  have right := exec_storeWordAt (s := d) (src := 8) (tmp := 10) (base := 4)
    (a := R) (index := 3) (i := i.val) (j := b.val) h.dst h.idx
    (by omega : R+i.val < 2^s.width) (by decide) r (by omega)
  have run : Exec s.width save y z 7 :=
    thenDo 6 (exec_wordAdd h.ptr h.len (by omega)) <|
    thenDo 5 (exec_wordAdd (u := p+n) (v := 1) rfl (by exact h.one) (by omega)) <|
    thenDo 3 left <| thenDo 1 right
      (exec_wordAdd (x := e) (u := i.val) (v := 1) (by exact h.idx) (by exact h.one) (by omega))
  have mem (j) (hl : j ≠ L+i.val) (hr : j ≠ R+i.val) : z.mem j = y.mem j := by
    simp [z,e,d,m,Data.set,Data.write,hl,hr]
  refine ⟨z,run,⟨h.one,h.len⟩,h.zero,rfl,h.dst,h.radix,h.ptr,h.total,
    fun k => (mem _ (by omega) (by omega)).trans (h.keys k),?_,room,h.pos,
    (mem _ (by omega) (by omega)).trans h.header₁,(mem _ (by omega) (by omega)).trans h.header₂,
    ?_,?_,?_,fun j hj => (mem _ (by omega) (by omega)).trans (h.outside j hj)⟩
  · intro k hk
    unfold base
    exact (mem _ (by omega) (by omega)).trans (h.table k hk)
  · intro k hk
    change z.mem (L+k.val) = _
    by_cases eq : k = i
    · subst k; simp [z,e,d,Data.set,Data.write,Function.update_of_ne (show L+i.val ≠ R+i.val by omega)]
    rw [Function.update_of_ne eq,mem _ (by omega) (by omega)]
    exact h.left k (by omega)
  · intro k hk
    change z.mem (R+k.val) = _
    by_cases eq : k = i
    · subst k; simp [z,e,Data.set,Data.write]
    rw [Function.update_of_ne eq,mem _ (by omega) (by omega)]
    exact h.right k (by omega)
  intro k hk
  have ne : k ≠ 3 ∧ k ≠ 9 ∧ k ≠ 10 :=
    (show ∀ k : Reg, Saved k → k ≠ 3 ∧ k ≠ 9 ∧ k ≠ 10 by decide) k hk
  simp [z,e,d,m,Data.set,Data.write,ne.1,ne.2.1,ne.2.2,h.saved k hk]

end
end GraphAlgorithms.Quantile.Machine.Bucket.Online
