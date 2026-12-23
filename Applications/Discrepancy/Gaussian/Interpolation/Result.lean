import Applications.Discrepancy.Gaussian.Interpolation.Table

/-! Complete the matrix header and restore register zero, which
the paired solver uses to address its input. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Interpolation
open Sampling
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k : ℕ} {s a t : X} {A : Table n} {x : ℚ} {c : Fin (n+1)}

def header : Backfill 48 := ⟨0,35,33,33,2,by decide⟩
def grid : Prog := .seq fill (.seq (.op (.const 0 (.word 3))) header.program)
def gridCost (n : ℕ) := fillCost (n+1)+(1+7)

theorem grid_spec (fit : gridEnd n < 2^w) (h : Header s n) :
    ∃ t, Exec w grid s t (gridCost n) ∧ t.regs 0 = .inl 0 ∧
      OutputsSlice t.mem 0 ((squareEnc ℚ).encode ⟨n+1,gridMatrix n⟩) ∧
      Header t n ∧ ∀ i, gridEnd n ≤ i → t.mem i = s.mem i := by
  obtain ⟨a,run,out,k,rest⟩ := fill_spec fit h
  have g := h.keep k
  have small : n+1 < 2^w := (Nat.le_mul_self (n+1)).trans_lt ((Nat.le_add_left ..).trans_lt out.fit)
  let b := a.set 0 (.inl 3)
  obtain ⟨t,write,ptr,answer,regs,f⟩ := header.spec (s := b) (p := 0) (A := gridMatrix n)
    (by exact g.one) (by exact g.len) (by exact g.len) rfl small small (out.keep rfl)
  obtain ⟨p,ret,_,_,cells,_⟩ := answer
  have eq : p = 0 := Sum.inl.inj (ret.symm.trans ptr)
  subst p
  have large : 3 ≤ gridEnd n := Nat.le_add_right ..
  have u : High a t := fun i hi =>
    (regs i (by change i ≠ 0; omega) (by change i ≠ 2; omega)).trans
      (Function.update_of_ne (by omega : i ≠ 0) _ _)
  exact ⟨_,run.seq ((exec_word (large.trans_lt fit)).seq write),ptr,cells,g.keep u,
    fun i hi => (f i (Or.inr (large.trans hi))).trans (rest i (Or.inr hi))⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Interpolation
