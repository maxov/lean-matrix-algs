import Algorithms.Matrix.Sparse.Representation

/-! Read one coordinate and advance the scan index. Both workspace
interleaving and incidence construction consume this register layout. -/
noncomputable section
namespace MatrixAlgorithms.COO
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {m n z w r c v : ℕ} {A : COO m n z} {s : D}

def readEntry : Block :=
  .seq (loadAt 8 11 7 3) <| .seq (loadAt 9 11 5 3) <|
    .seq (loadAt 10 11 6 3) (.op (.alu .wordAdd 3 ![3,1]))

theorem Arrays.read (ar : Arrays s r c v A) (k : Fin z)
    (idx : s.regs 3 = .inl k.val) (one : s.regs 1 = .inl 1)
    (row : s.regs 7 = .inl r) (col : s.regs 5 = .inl c) (val : s.regs 6 = .inl v)
    (rows : m < 2^w) (cols : n < 2^w)
    (hr : r+z < 2^w) (hc : c+z < 2^w) (hv : v+z < 2^w) :
    ∃ t, Exec w readEntry s t 7 ∧ t.regs 3 = .inl (k.val+1) ∧
      t.regs 8 = .inl (A.row k).val ∧ t.regs 9 = .inl (A.col k).val ∧
      t.regs 10 = .inr (A.value k) ∧ t.mem = s.mem ∧
      ∀ j ∉ ({3,8,9,10,11} : Set Reg), t.regs j = s.regs j := by
  have rr := exec_loadWordAt (w := w) (dst := 8) (tmp := 11) row idx
    (by omega) ((A.row k).isLt.trans rows) (ar.row k)
  let d₁ := (s.set 11 (.inl (r+k.val))).set 8 (.inl (A.row k).val)
  have cc := exec_loadWordAt (s := d₁) (w := w) (dst := 9) (tmp := 11) (base := 5)
    (index := 3) (a := c) (i := k.val) col idx (by omega) ((A.col k).isLt.trans cols) (ar.col k)
  let d₂ := (d₁.set 11 (.inl (c+k.val))).set 9 (.inl (A.col k).val)
  have vv := exec_loadFieldAt (s := d₂) (w := w) (dst := 10) (tmp := 11) (base := 6)
    (index := 3) (a := v) (i := k.val) val idx (by omega) (ar.weight k)
  let d₃ := (d₂.set 11 (.inl (v+k.val))).set 10 (.inr (A.value k))
  have inc := exec_wordAdd (x := d₃) (w := w) (dst := 3) (a := 3) (b := 1)
    (u := k.val) (v := 1) idx one (by omega)
  refine ⟨_,rr.seq (cc.seq (vv.seq inc)),rfl,rfl,rfl,rfl,rfl,?_⟩
  intro j hj
  simp at hj
  simp [d₃,d₂,d₁,Data.set,hj]

end MatrixAlgorithms.COO
