import Algorithms.Matrix.Vector.Kernel

/-! Read-only reductions for sums, inner products and matrix-vector products. The accumulator starts at zero even for length zero. -/
namespace MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic
noncomputable section

def reduceStep (element : Block) : Block := .seq element <|
  .seq (.op (.alu .add 11 ![11,8])) (.op (.alu .wordAdd 3 ![3,1]))

def reduce (element : Block) : Block :=
  .seq (.op (.const 3 (.word 0))) <| .seq (.op (.const 11 (.rational 0))) <|
  .loop (belowLength 3 2) (reduceStep element)

variable {n w p q : ℕ} {s : D} {x y : Vec n}

private def partialSum (v : Vec n) (i : ℕ) :=
  ∑ j ∈ Finset.range i, if h : j < n then v ⟨j,h⟩ else 0

private structure Inv (s : D) (v : Vec n) (i : ℕ) (d : D) : Prop where
  keep : Keep s d
  idx : d.regs 3 = .inl i
  acc : d.regs 11 = .inr (partialSum v i)
  mem : d.mem = s.mem

/-- Evaluate an element in register 8 and add it to the running sum.
The element code may use registers 8–10 but must preserve the accumulator. -/
theorem reduce_spec {element : Block} {b : ℕ} (v : Vec n)
    (head : Bounds s n) (fit : n < 2^w)
    (eval : ∀ (j : Fin n) d, Keep s d → d.mem = s.mem → d.regs 3 = .inl j.val →
      ∃ e, ExecWithin w element d e b ∧ e.regs 8 = .inr (v j) ∧ e.regs 3 = .inl j.val ∧
        e.regs 11 = d.regs 11 ∧ Keep d e ∧ e.mem = d.mem) :
    ∃ t, ExecWithin w (reduce element) s t (1 + (1 + (n * (b+4) + 2))) ∧
      t.regs 11 = .inr (∑ j, v j) ∧ Keep s t ∧ t.mem = s.mem := by
  let d₀ := (s.set 3 (.inl 0)).set 11 (.inr 0)
  have start : Inv s v 0 d₀ := by
    refine ⟨?_, rfl, ?_, rfl⟩
    · intro l hl
      obtain ⟨h3, _, _, _, h11⟩ := protected_ne hl
      simp [d₀, Data.set, h3, h11]
    · simp [d₀, Data.set, partialSum]
  have next (i : ℕ) (d : D) (h : Inv s v i d) (hi : i < n) :
      ∃ t, ExecWithin w (reduceStep element) d t (b+2) ∧ Inv s v (i+1) t := by
    let j : Fin n := ⟨i,hi⟩
    obtain ⟨e, run, value, idx, acc, keep, mem⟩ := eval j d h.keep h.mem h.idx
    have k := h.keep.trans keep
    have one := (k 1 (by decide)).trans head.one
    have sum := exec_add (dst := 11) (w := w) (acc.trans h.acc) value
    refine ⟨_, run.seq (sum.seq (exec_wordAdd (dst := 3) (a := 3) (b := 1) (u := i) (v := 1)
      (by exact idx) (by exact one) (by omega))).within, ?_, rfl, ?_, mem.trans h.mem⟩
    · intro l hl
      obtain ⟨h3, _, _, _, h11⟩ := protected_ne hl
      simp [Data.set, h3, h11, k l hl]
    · rw [show partialSum v (i+1) = partialSum v i + v j by
        simp [partialSum, Finset.sum_range_succ, hi, j]]
      rfl
  obtain ⟨t, loop, h⟩ := scan 3 2 fit (Inv s v)
    (fun _ _ d => ⟨d.idx, (d.keep 2 (by decide)).trans head.len⟩) start next
  have init := exec_word (s := s) (dst := 3) (Nat.two_pow_pos w)
  refine ⟨t, init.within.seq (exec_zero.within.seq loop), ?_, h.keep, h.mem⟩
  rw [h.acc]
  simp [partialSum, ← Fin.sum_univ_eq_sum_range]


def dot : Block := reduce (.seq (pair 4) (.op (.alu .mul 8 ![8,9])))

theorem reduceWith_spec {op : Block} {f : ℝ → ℝ → ℝ} {b : ℕ}
    (operate : ∀ (d : D) (u v : ℝ), Keep s d → d.regs 8 = .inr u → d.regs 9 = .inr v →
      ∃ e, Exec w op d e b ∧ e.regs 8 = .inr (f u v) ∧ RAMLib.Frame {8,10} ∅ d e)
    (head : Bounds s n) (left : s.regs 4 = .inl p) (right : s.regs 5 = .inl q)
    (fit : n < 2^w) (hp : p+n ≤ 2^w) (hq : q+n ≤ 2^w)
    (hx : Holds s p x) (hy : Holds s q y) :
    ∃ t, ExecWithin w (reduce (.seq (pair 4) op)) s t (1 + (1 + (n * (4+b+4) + 2))) ∧
      t.regs 11 = .inr (∑ i, f (x i) (y i)) ∧ Keep s t ∧ t.mem = s.mem := by
  apply reduce_spec (b := 4+b) (fun j => f (x j) (y j)) head fit
  intro j d keep mem idx
  have read := pair_spec ((keep 4 (by decide)).trans left) ((keep 5 (by decide)).trans right)
    idx (by omega : p+j.val < 2^w) (by omega)
    ((congrFun mem _).trans (hx j)) ((congrFun mem _).trans (hy j))
  have live : Keep s (loaded d (p+j.val) (q+j.val) (x j) (y j)) := by
    intro l hl
    obtain ⟨_,h8,h9,h10,_⟩ := protected_ne hl
    simp [loaded,Data.set,h8,h9,h10,keep l hl]
  obtain ⟨e,run,out,frame⟩ := operate _ _ _ live rfl rfl
  refine ⟨_,(read.seq run).within,out,(frame.reg 3 (by decide)).trans idx,
    frame.reg 11 (by decide),?_,frame.mem_eq⟩
  intro l hl
  obtain ⟨_, h8, h9, h10, _⟩ := protected_ne hl
  refine (frame.reg l (by simp [h8,h10])).trans ?_
  simp [loaded, Data.set, h8, h9, h10]

theorem reducePair_spec {op : Block} {f : ℝ → ℝ → ℝ} {b : ℕ} (h : Binary op f b)
    (head : Bounds s n) (left : s.regs 4 = .inl p) (right : s.regs 5 = .inl q)
    (fit : n < 2^w) (hp : p+n ≤ 2^w) (hq : q+n ≤ 2^w)
    (hx : Holds s p x) (hy : Holds s q y) :
    ∃ t, ExecWithin w (reduce (.seq (pair 4) op)) s t (1 + (1 + (n * (4+b+4) + 2))) ∧
      t.regs 11 = .inr (∑ i, f (x i) (y i)) ∧ Keep s t ∧ t.mem = s.mem :=
  reduceWith_spec (fun d u v _ => h.2 w d u v) head left right fit hp hq hx hy

theorem dot_spec (head : Bounds s n) (left : s.regs 4 = .inl p) (right : s.regs 5 = .inl q)
    (fit : n < 2^w) (hp : p+n ≤ 2^w) (hq : q+n ≤ 2^w)
    (hx : Holds s p x) (hy : Holds s q y) :
    ∃ t, ExecWithin w dot s t (1 + (1 + (n * 9 + 2))) ∧
      t.regs 11 = .inr (dotProduct x y) ∧ Keep s t ∧ t.mem = s.mem :=
  reducePair_spec multiply head left right fit hp hq hx hy

def sum : Block := reduce (loadAt 8 10 4 3)

theorem sum_spec (head : Bounds s n) (left : s.regs 4 = .inl p)
    (fit : n < 2^w) (hp : p+n ≤ 2^w) (hx : Holds s p x) :
    ∃ t, ExecWithin w sum s t (1 + (1 + (n * 6 + 2))) ∧
      t.regs 11 = .inr (∑ j, x j) ∧ Keep s t ∧ t.mem = s.mem := by
  apply reduce_spec (b := 2) x head fit
  intro j d keep mem idx
  have read := exec_loadFieldAt (dst := 8) (tmp := 10) ((keep 4 (by decide)).trans left)
    idx (by omega : p+j.val < 2^w) ((congrFun mem _).trans (hx j))
  refine ⟨_, read.within, rfl, idx, rfl, ?_, rfl⟩
  intro l hl
  obtain ⟨_, h8, _, h10, _⟩ := protected_ne hl
  simp [Data.set, h8, h10]

end
end MatrixAlgorithms.Kernel
