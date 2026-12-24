import Algorithms.Matrix.Separation.Theory.Correct
import Algorithms.Matrix.Rational.Theory.Growth

/-! The border blocks recording witnesses participate in exactly the same
elimination as the active matrix. The minor bound therefore controls all
saved directions without a separate height argument for back substitution. -/
namespace MatrixAlgorithms.PSD
open Matrix MatrixAlgorithms.Rational
variable {n b k m : ℕ} {A : Matrix (Fin n) (Fin n) ℚ} {v : Fin n → ℚ}
  {Q : Table n}

def witnessBits (n b : ℕ) := 12 * minorBits (n+n) b + 3

private theorem one_small (b : ℕ) : Small 1 (2^b) := by
  simp [Rational.Small,Nat.one_le_two_pow]

private theorem augment_small (small : ∀ i j, Small (A i j) (2^b))
    (a c : Index n) : Small (augment A a c) (2^b) := by
  have zero : Small 0 (2^b) := by simp [Rational.Small,Nat.one_le_two_pow]
  rcases a with i|i <;> rcases c with j|j
  · exact small i j
  · rw [augment]; split <;> first | exact one_small _ | exact zero
  · rw [augment]; split <;> first | exact one_small _ | exact zero
  exact zero

theorem controlled_augment (small : ∀ i j, Small (A i j) (2^b)) :
    Controlled (augment A) n (minorBits (n+n) b) := by
  have init := controlled_start (augment A) b (augment_small small)
  rw [show Fintype.card (Index n) = n+n by simp [Index]] at init
  obtain ⟨u,hu,bound⟩ := init
  exact ⟨u,hu,fun I _ _ le => bound I (by omega)⟩

theorem controlled_residual (h : Controlled Q (m+1) k)
    (sym : ∀ a c, Q a c = Q c a) (i : Fin n) :
    Controlled (Rational.residual Q (.inl i)) m k := by
  by_cases zero : Q (.inl i) (.inl i) = 0
  · rw [residual_zero zero]
    exact h.skip
  exact h.step sym _ zero

private theorem witness_small (h : Controlled Q m k) (i j r : Fin n) :
    Small (witness Q i j r) (2^(12*k+3)) := by
  have entry (a c : Index n) : Small (Q a c) (2^(k+k)) := by
    rw [pow_add]
    exact h.entry a c
  have f (p q) : Small (top Q p q) (2^(k+k)) := entry _ _
  have d (p) : Small (direction Q p r) (2^(k+k)) := entry _ _
  unfold witness
  split
  · exact (d i).mono (Nat.pow_le_pow_right (by decide) (by omega))
  have left := ((f j i).add (f j i)).mul (d j)
  have right := ((f j j).add (one_small _)).mul (d i)
  rw [← pow_add,← two_mul] at left
  rw [← pow_add] at right
  dsimp only
  rw [sub_eq_add_neg]
  exact (left.add right.neg).mono (Nat.pow_le_pow_right (by decide) (by omega))

private theorem sweep_small {rows : List (Fin n)}
    (sym : ∀ a c, Q a c = Q c a) (h : Controlled Q rows.length k)
    (answer : sweep rows Q = some v) (r : Fin n) :
    Small (v r) (2^(12*k+3)) := by
  induction rows generalizing Q with
  | nil => contradiction
  | cons i rows ih =>
    cases e : detect Q i with
    | some j =>
      rw [sweep,e,Option.some.injEq] at answer
      exact answer ▸ witness_small h i j r
    | none =>
      exact ih (residual_symm sym (.inl i)) (controlled_residual h sym i)
        (by simpa [sweep,e,freeze_eq] using answer)

/-- Bound both the absolute numerator and denominator of every coordinate
of every returned witness in terms of the input entry bit bound. -/
theorem separate_small (sym : Aᵀ = A) (small : ∀ i j, Small (A i j) (2^b))
    (h : separate A = some v) (i : Fin n) : Small (v i) (2^witnessBits n b) := by
  apply sweep_small (rows := List.finRange n) (k := minorBits (n+n) b)
    (augment_symm sym) _ h i
  rw [List.length_finRange]
  exact controlled_augment small

end MatrixAlgorithms.PSD
