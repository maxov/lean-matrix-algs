import Algorithms.Solvers.ConjugateGradient.Theory

/-! Executable rational arrays implement all four components of the real
conjugate gradient state. -/
noncomputable section
namespace MatrixAlgorithms.ConjugateGradient.Rational
open RationalVector

variable {n : ℕ} {f g : Vector ℚ n → Vector ℚ n} {A B : Vec n → Vec n}

def embedState (s : State ℚ (Vector ℚ n)) : State ℝ (Vec n) :=
  ⟨embed s.x, embed s.r, embed s.p, s.prev⟩

private theorem step_embed
    (hf : ∀ y, embed (f y) = A (embed y)) (hg : ∀ y, embed (g y) = B (embed y))
    (s : State ℚ (Vector ℚ n)) :
    embedState (step dot f g s) = step dotProduct A B (embedState s) := by
  simp [step, prepare, finish, embedState, embed_add, embed_sub, embed_smul,
    dot_embed, hf, hg]

theorem iterate_embed
    (hf : ∀ y, embed (f y) = A (embed y)) (hg : ∀ y, embed (g y) = B (embed y))
    (b x : Vector ℚ n) (k : ℕ) :
    embedState (iterate dot f g b x k) = iterate dotProduct A B (embed b) (embed x) k := by
  induction k with
  | zero => simp [iterate_zero, embedState, embed_sub, hf]
  | succ k ih => rw [iterate_succ, iterate_succ, step_embed hf hg, ih]

theorem exact_solution {A B : Vec n →ₗ[ℝ] Vec n} {m M : ℝ} {z : Vec n} {b : Vector ℚ n}
    (h : Chebyshev.Spectrum A B m M)
    (hf : ∀ y, embed (f y) = A (embed y)) (hg : ∀ y, embed (g y) = B (embed y))
    (x : Vector ℚ n) (sol : A z = embed b) :
    f (iterate dot f g b x n).x = b := by
  have answer := ConjugateGradient.exact_solution h sol (embed x) le_rfl
  rw [← iterate_embed hf hg, embedState, ← hf] at answer
  ext i hi
  have hx := congrFun answer ⟨i,hi⟩
  simpa [embed] using hx

end MatrixAlgorithms.ConjugateGradient.Rational
