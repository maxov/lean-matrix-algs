import Algorithms.Matrix.Sparse.Theory.Scatter
import Algorithms.Matrix.Sparse.Theory.Support
import Algorithms.Matrix.Indexed.WeightedScatter

/-! Weighted scatter with a compact output indexed by the keys actually
used. Both source and destination use the same indexing as COO.pack.
Input preparation (including assigning the compact indices) is external. -/
noncomputable section
namespace MatrixAlgorithms.Indexed
open Finset Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {I K : Type} [DecidableEq K] (A : Finset I) (key : I → K) (val : I → ℝ)

def compact : Updates where
  m := A.card
  n := (A.image key).card
  index i := (A.image key).equivFin
    ⟨_,mem_image_of_mem key (A.equivFin.symm i).property⟩
  values := COO.pack A val

theorem compact_result :
    result (compact A key val) =
      List.ofFn (COO.pack (A.image key) (COO.scatter A.toList key val).1) := by
  classical
  apply congrArg List.ofFn
  funext j
  let B := A.image key
  let a := (B.equivFin.symm j).val
  let f (v : I) := if a = key v then val v else 0
  have table : (COO.scatter A.toList key val).1 a = ∑ v ∈ A, f v := by
    rw [COO.scatter_finset,sum_filter]
    simp only [f,eq_comm]
  change scattered (compact A key val).index (COO.pack A val) 0 j = (COO.scatter A.toList key val).1 a
  rw [table,← sum_attach A f]
  simp only [scattered,Pi.zero_apply,zero_add]
  apply Fintype.sum_equiv A.equivFin.symm
  intro i
  have eq (v : ↥B) : j = B.equivFin v ↔ a = v.val := by
    rw [← B.equivFin.symm.injective.eq_iff,Equiv.symm_apply_apply,Subtype.ext_iff]
  have h := eq ⟨_,mem_image_of_mem key (A.equivFin.symm i).property⟩
  exact if_congr h rfl rfl

def CompactRun (w : ℕ) :=
  ExecutesSlice (M := real) w (weighted.program 5)
    (.initList (.inl 0) (updatesEnc.encode (compact A key val)))
    (vectorEnc.encode (List.ofFn (COO.pack (A.image key) (COO.scatter A.toList key val).1)))
    (4*(A.image key).card + 11*A.card + 18)

theorem compact_run {w : ℕ} (wide : 8 ≤ w) (room : 3*A.card+3 < 2^w) :
    CompactRun A key val w := by
  have fit : dest (compact A key val) + (compact A key val).n < 2^w := by
    have : (A.image key).card ≤ A.card := card_image_le
    simp only [dest,compact]
    omega
  obtain ⟨_,run,out,_⟩ := weighted_spec (compact A key val) rfl (initial_slice _) fit
  rw [compact_result] at out
  exact out.halt run ((by decide : weighted.size < 2^8).trans_le (Nat.pow_le_pow_right (by decide) wide))

end MatrixAlgorithms.Indexed
