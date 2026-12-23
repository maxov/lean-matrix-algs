import Algorithms.Matrix.Indexed.Kernel
import Algorithms.Machine.Memory.Scratch

/-! Group an index stream into a fresh table. Count occurrences or
sum values gathered by a second index stream. The inputs can occupy
independent regions on either side of the destination. -/
noncomputable section
namespace MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {m n z p r c v w : ℕ} {s : D} {row : Fin z → Fin n} {col : Fin z → Fin m} {x : Vec m}

def frequency (row : Fin z → Fin n) := scattered row (fun _ => 1) 0

def histogram : Block := zeroScatter (.seq (loadAt 9 10 7 3) (.op (.const 8 (.rational 1))))

theorem histogram_spec (head : Bounds s z) (dest : s.regs 4 = .inl p)
    (cur : s.regs 13 = .inl p) (rows : s.regs 14 = .inl n) (keys : s.regs 7 = .inl r)
    (room : p+n < 2^w) (hr : r+z ≤ 2^w) (fit : z < 2^w)
    (sep : r+z ≤ p ∨ p+n ≤ r) (hi : Indices s r row) :
    ∃ t, Exec w histogram s t (4*n+z*10+7) ∧
      Writes w histogram s p n ∧ Holds t p (frequency row) ∧ t.regs 13 = .inl (p+n) ∧
      Frame (M := real) {3,8,9,10,11,13} (Set.Ico p (p+n)) s t := by
  apply zeroScatter_spec cur rows head.one room
  intro d regs rest zero
  apply scatter_spec row (fun _ => 1) 0 (b := 3)
    ⟨(regs 1 (by decide)).trans head.one,(regs 2 (by decide)).trans head.len⟩
    ((regs 4 (by decide)).trans dest) fit room.le zero rfl
  intro i e keep old idx
  have ptr := (keep 7 (by decide)).trans ((regs 7 (by decide)).trans keys)
  have read := exec_loadWordAt (dst := 9) (tmp := 10) ptr idx (by omega : r+i.val < 2^w)
    (by omega : (row i).val < 2^w) ((old _ (by omega)).trans ((rest _ (by omega)).trans (hi i)))
  refine ⟨_,read.seq exec_one,rfl,rfl,idx,?_,rfl⟩
  intro j hj
  obtain ⟨_,a,b,c,_⟩ := protected_ne hj
  simp [Data.set,a,b,c]

def gatherEntry : Block :=
  .seq (loadAt 9 10 7 3) <| .seq (loadAt 8 10 5 3) (loadAt 8 10 12 8)

theorem gatherEntry_spec (i : Fin z) (idx : s.regs 3 = .inl i.val)
    (rp : s.regs 7 = .inl r) (cp : s.regs 5 = .inl c) (vp : s.regs 12 = .inl v)
    (hr : r+z ≤ 2^w) (hc : c+z ≤ 2^w) (hv : v+m ≤ 2^w) (hn : n ≤ 2^w)
    (a : Indices s r row) (b : Indices s c col) (u : Holds s v x) :
    ∃ t, Exec w gatherEntry s t 6 ∧ t.regs 9 = .inl (row i).val ∧
      t.regs 8 = .inr (x (col i)) := by
  refine ⟨_,thenDo 4 (exec_loadWordAt rp idx (by omega) (by omega) (a i)) <|
    thenDo 2 (exec_loadWordAt (a := c) (i := i.val) (by exact cp)
      (by exact idx) (by omega) (by omega) (b i))
      (exec_loadFieldAt (a := v) (i := (col i).val) (by exact vp)
        rfl (by omega) (u _)),rfl,rfl⟩

theorem gatherSum_spec (head : Bounds s z) (dest : s.regs 4 = .inl p)
    (cur : s.regs 13 = .inl p) (rows : s.regs 14 = .inl n)
    (rp : s.regs 7 = .inl r) (cp : s.regs 5 = .inl c) (vp : s.regs 12 = .inl v)
    (room : p+n < 2^w) (hr : r+z ≤ 2^w) (hc : c+z ≤ 2^w) (hv : v+m ≤ 2^w)
    (fit : z < 2^w) (sr : r+z ≤ p ∨ p+n ≤ r) (sc : c+z ≤ p ∨ p+n ≤ c)
    (sv : v+m ≤ p ∨ p+n ≤ v)
    (a : Indices s r row) (b : Indices s c col) (u : Holds s v x) :
    ∃ t, Exec w (zeroScatter gatherEntry) s t (4*n+z*13+7) ∧
      Writes w (zeroScatter gatherEntry) s p n ∧ Holds t p (scattered row (x ∘ col) 0) ∧
      t.regs 13 = .inl (p+n) ∧ Frame (M := real) {3,8,9,10,11,13} (Set.Ico p (p+n)) s t := by
  apply zeroScatter_spec cur rows head.one room
  intro d regs rest zero
  apply scatter_spec row (x ∘ col) 0 (b := 6)
    ⟨(regs 1 (by decide)).trans head.one,(regs 2 (by decide)).trans head.len⟩
    ((regs 4 (by decide)).trans dest) fit room.le zero rfl
  intro i e keep old idx
  obtain ⟨f,read,key,val⟩ := gatherEntry_spec (row := row) (col := col) (x := x) i idx
    ((keep 7 (by decide)).trans ((regs 7 (by decide)).trans rp))
    ((keep 5 (by decide)).trans ((regs 5 (by decide)).trans cp))
    ((keep 12 (by decide)).trans ((regs 12 (by decide)).trans vp)) hr hc hv (by omega)
    (fun j => (old _ (by omega)).trans ((rest _ (by omega)).trans (a j)))
    (fun j => (old _ (by omega)).trans ((rest _ (by omega)).trans (b j)))
    (fun j => (old _ (by omega)).trans ((rest _ (by omega)).trans (u j)))
  have frame := Frame.scratch read.within {8,9,10} (by decide)
  refine ⟨_,read,key,val,(frame.reg 3 (by decide)).trans idx,?_,frame.mem_eq⟩
  intro j hj
  obtain ⟨_,a,b,c,_⟩ := protected_ne hj
  exact frame.reg j (by simp [a,b,c])

end MatrixAlgorithms.Kernel
