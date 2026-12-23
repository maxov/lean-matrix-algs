import Applications.Discrepancy.Gaussian.Determinant.Work
import Applications.Discrepancy.Gaussian.Theory.Charpoly

/-! Entries of tI−A. Only the real component requires an index
comparison. The imaginary component is negated unconditionally. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Sampling
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k : ℕ} {s a t : X} {A : Table n} {x : ℚ} {c : Fin (n+1)}

def diag : Prog :=
  .seq (.op (.alu .wordDiv 9 ![3,32])) <| .seq (.op (.alu .wordMod 10 ![3,32])) <|
  .seq (.op (.const 8 (.rational 0))) (replaceIf (.test .wordEq ![9,10]) 8 45)

theorem diag_spec (z : Fin (n*n)) (dim : s.regs 32 = .inl n) (val : s.regs 45 = .inr x)
    (idx : s.regs 3 = .inl z.val) (fit : n < 2^w) (room : n*n < 2^w) :
    ∃ t, Exec w diag s t 5 ∧ t.regs 8 = .inr (flat (scalarR n x) z).1 ∧
      Frame {8,9,10} ∅ s t := by
  let a := ((s.set 9 (.inl z.divNat.val)).set 10 (.inl z.modNat.val)).set 8 (.inr 0)
  have test : (Cond.test (M := Q) .wordEq ![9,10]).eval w a =
      some (decide (z.divNat = z.modNat)) := by
    simp [Cond.eval,admissible,evalTest,Fin.forall_fin_two,a,Data.set]
    exact ⟨⟨z.divNat.isLt.trans fit,z.modNat.isLt.trans fit⟩,⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩⟩
  obtain ⟨t,run,out,_⟩ := replaceIf_spec (s := a) (a := 8) (b := 45) (x := 0) (y := x)
    rfl (by exact val) test
  have pos := Nat.zero_lt_of_lt z.modNat.isLt
  have go : Exec w diag s t 5 :=
    thenDo 4 (exec_wordDiv idx dim (z.isLt.trans room) fit pos) <|
    thenDo 3 (exec_wordMod (i := z.val) (j := n) (by exact idx) (by exact dim)
      (z.isLt.trans room) fit pos) (exec_zero.seq run)
  refine ⟨_,go,?_,Frame.scratch go.within _ (by decide)⟩
  rw [out]
  by_cases h : z.divNat = z.modNat <;> simp [flat,scalarR,h]

def realPart : Prog :=
  .seq diag (.seq (loadAt 9 10 36 3) (.op (.alu .sub 8 ![8,9])))

def imagPart : Prog := .seq (loadAt 8 10 37 3) (.op (.alu .neg 8 ![8]))

theorem realPart_spec (z : Fin (n*n)) (dim : s.regs 32 = .inl n) (val : s.regs 45 = .inr x)
    (idx : s.regs 3 = .inl z.val) (ptr : s.regs 36 = .inl p) (fit : n < 2^w)
    (data : ArrayAt s w p (flat (A.map Prod.fst))) :
    ∃ t, Exec w realPart s t 8 ∧ t.regs 8 = .inr (flat (scalarR n x-A) z).1 ∧
      Frame {8,9,10} ∅ s t := by
  have room := data.fit
  obtain ⟨a,go,diag,f⟩ := diag_spec z dim val idx fit (by omega)
  have read := exec_loadFieldAt (w := w) (dst := 9) (tmp := 10)
    ((f.reg 36 (by decide)).trans ptr) ((f.reg 3 (by decide)).trans idx)
    (by omega) ((congrFun f.mem_eq _).trans (data.cell z))
  have aux : ∃ t, Exec w realPart s t 8 ∧ t.regs 8 = .inr (flat (scalarR n x-A) z).1 :=
    ⟨_,thenDo 3 go <| thenDo 1 read
      (exec_sub (x := (flat (scalarR n x) z).1) (y := (flat A z).1) (by exact diag) rfl),rfl⟩
  obtain ⟨_,run,out⟩ := aux
  exact ⟨_,run,out,Frame.scratch run.within _ (by decide)⟩

theorem imagPart_spec (z : Fin (n*n)) (x : ℚ) (idx : s.regs 3 = .inl z.val)
    (ptr : s.regs 37 = .inl q) (data : ArrayAt s w q (flat (A.map Prod.snd))) :
    ∃ t, Exec w imagPart s t 3 ∧ t.regs 8 = .inr (flat (scalarR n x-A) z).2 ∧
      Frame {8,10} ∅ s t := by
  have room := data.fit
  have eq : (flat (scalarR n x-A) z).2 = -(flat A z).2 := by
    by_cases h : z.divNat = z.modNat <;> simp [flat,scalarR,h]
  rw [eq]
  have aux : ∃ t, Exec w imagPart s t 3 ∧ t.regs 8 = .inr (-(flat A z).2) :=
    ⟨_,thenDo 1 (exec_loadFieldAt ptr idx (by omega) (data.cell z))
      (exec_neg (x := (flat A z).2) rfl),rfl⟩
  obtain ⟨_,run,out⟩ := aux
  exact ⟨_,run,out,Frame.scratch run.within _ (by decide)⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Sampling
