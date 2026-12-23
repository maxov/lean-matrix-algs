import Applications.Cut.Nonuniform.Gram.Header
import Algorithms.Matrix.RowMajor.Backfill

/-! Return the transpose of the factor as an ordinary rectangular table.
The row count, vertex count and flat length precede the entries. -/
namespace SC.GramRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open MatrixAlgorithms.Dense

variable {n m w i p j k t l : ℕ} {s a b : Scores.State} {A : Fin n → Fin n → ℚ}
    {x : Fin n} {q : ℚ} {v : Fin n → ℚ}

def table (F : Factor n) : Table ℚ := ⟨F.1,n,Matrix.of fun i y => F.2 y i⟩

def slotsOut : Backfill 28 := ⟨8,1,9,2,10,by decide⟩

def finish : Block := slotsOut.program

theorem finish_spec {F : Factor n} (h : Header s n n)
    (ptr : s.regs 8 = .inl p) (dim : s.regs 9 = .inl F.1)
    (out : Stack s p F) (room : p+F.1*n < 2^w)
    (valid : 3 ≤ p) (fn : n < 2^w) (fm : F.1 < 2^w) :
    ∃ a, Exec w finish s a 7 ∧ slice 8 (tableEnc ℚ) w (table F) a := by
  obtain ⟨q,rfl⟩ : ∃ q, p = q+3 := ⟨p-3,by omega⟩
  have mat : ArrayAt s w (q+3) (flat (table F).A) := by
    refine ⟨room,?_⟩
    intro u
    have eq : u.modNat.val+n*u.divNat.val = u.val := congrArg Fin.val
      (finProdFinEquiv.apply_symm_apply u)
    have e := out u.divNat u.modNat
    rw [eq] at e
    exact e
  obtain ⟨d,run,_,result,_⟩ := slotsOut.spec h.one dim h.dim ptr fm fn mat
  exact ⟨_,run,result⟩

end SC.GramRAM
