import Algorithms.Matrix.Separation.Binary.Step
import Algorithms.Matrix.Separation.Theory.Height
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Bit-length bounds along the binary sweep

The augmented matrix always has twice the declared row dimension.
Bounding its rational entries by the corresponding minor ratios handles
singular pivots and arbitrary initial table contents without a promise.
-/
namespace MatrixAlgorithms.PSD
namespace Binary
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM MatrixAlgorithms.Rational
open scoped RatTable
variable {T : RatTable} {s : Cursor} {steps : List ℕ} {k n m : ℕ}

private theorem rows_le (T : RatTable) : T.numRows ≤ (RatTable.enc T).length := by
  rw [RatTable.enc_apply,length_encProd,encUnary_apply,List.length_replicate]
  omega

private theorem entry_small (T : RatTable) (i j : ℕ) :
    Small (T.entry i j) (2^(RatTable.enc T).length) := by
  unfold RowTable.entry
  by_cases hj : j < (T.rows.getD i []).length
  · rw [List.getD_eq_getElem _ _ hj]
    have h := RatTable.natAbs_num_and_den_lt_two_pow_enc (M := T) (j := i) (List.getElem_mem hj)
    exact ⟨h.1.le,h.2.le⟩
  rw [List.getD_eq_default _ _ (not_lt.mp hj)]
  exact ⟨Nat.zero_le _,Nat.one_le_two_pow⟩

private theorem symmetric_small (T : RatTable) (i j : Fin T.numRows) :
    Small (symmetric T i j) (2^(RatTable.enc T).length) := by
  rw [symmetric,Matrix.of_apply]
  split <;> exact entry_small T _ _

def bits (T : RatTable) := minorBits (T.numRows + T.numRows) (RatTable.enc T).length

def Valid (T : RatTable) (steps : List ℕ) (s : Cursor) : Prop :=
  s.2 ≤ steps.length ∧ ∃ Q : Table T.numRows, s.1 = tab Q ∧
    (∀ a b, Q a b = Q b a) ∧ Controlled Q (T.numRows-steps.length) (bits T)

theorem start (T : RatTable) : Valid T [] (initial T,0) :=
  ⟨le_rfl,_,initial_eq T,augment_symm (symmetric_transpose T),controlled_augment (symmetric_small T)⟩

theorem Valid.next (h : Valid T steps s) (a : ℕ)
    (pre : steps ++ [a] <+: List.range T.numRows) :
    Valid T (steps ++ [a]) (advance T.numRows s a) := by
  have lt := pre.length_le
  rw [List.length_append,List.length_range,List.length_singleton] at lt
  obtain ⟨idx,Q,tabEq,sym,ctrl⟩ := h
  have eq : T.numRows - steps.length = T.numRows - (steps ++ [a]).length + 1 := by
    simp only [List.length_append,List.length_singleton]
    omega
  rw [eq] at ctrl
  let i : Fin T.numRows := ⟨s.2,by omega⟩
  unfold advance
  split
  · exact ⟨by simp; omega,Q,tabEq,sym,ctrl.skip⟩
  refine ⟨by simp; omega,_,?_,residual_symm sym (.inl i),controlled_residual ctrl sym i⟩
  exact (congrArg (fun R => update R s.2) tabEq).trans (update_eq Q i)

def tableBits (m k : ℕ) :=
  2*m+1 + (2*m+1+m*(2*(m*(2*(6*k+6)+1))+1))

private theorem encoded {Q : Table n} (ctrl : Controlled Q m k) :
    (RatTable.enc (tab Q)).length ≤ tableBits (n+n) k := by
  apply RatTable.length_enc_le (b := 6*k+6) (RowTable.wellFormed_ofMatrix _)
  intro i hi j hj
  change i < n+n at hi
  change j < n+n at hj
  rw [RowTable.entry_ofMatrix_of_lt _ hi hj,Matrix.of_apply]
  let e : Index n ≃ Fin (n+n) := finSumFinEquiv
  have bound := ctrl.entry (e.symm ⟨i,hi⟩) (e.symm ⟨j,hj⟩)
  rw [← pow_add] at bound
  exact (length_encRat_le _ bound.1 bound.2).trans (by rw [Nat.size_pow]; omega)

def limit (T : RatTable) := 2 * tableBits (T.numRows+T.numRows) (bits T) + 1 + T.numRows

theorem Valid.size (h : Valid T steps s) (pre : steps <+: List.range T.numRows) :
    (cursorEnc s).length ≤ limit T := by
  obtain ⟨idx,Q,tabEq,_,ctrl⟩ := h
  have le := pre.length_le
  rw [List.length_range] at le
  rw [cursorEnc,length_encProd,encUnary_apply,List.length_replicate,tabEq]
  have := encoded ctrl
  unfold limit
  omega

theorem limit_poly : PolyBounded (fun T => (RatTable.enc T).length) limit := by
  have h : PolyBounded (fun T => (RatTable.enc T).length) (fun T => T.numRows) :=
    PolyBounded.self.mono rows_le
  change PolyBounded _ (fun T => limit T)
  unfold limit tableBits bits minorBits
  growth_poly

end Binary

end MatrixAlgorithms.PSD
