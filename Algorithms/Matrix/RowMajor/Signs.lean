import Algorithms.Matrix.Core.Memory
import Computation.Random.Sampling.Words.Layout
import Mathlib.Tactic.FinCases

/-! Fair bits viewed as a rectangular sign table. The address theorem
is shared by dense JL projection and sparse signed incidence demands. -/
noncomputable section
namespace MatrixAlgorithms
open RAMLib
variable {n r k p : ℕ}

def signLayout (k n : ℕ) : Words.Layout (k*n) 1 (Fin k → Fin n → Bool) :=
  Words.Layout.rows k (Words.Layout.bits (Equiv.refl (Fin n)))

theorem sign_at {t : Words.State} {front : Cells} (gap : front.length ≤ p)
    (h : Words.Written p (k*n) 1 (Words.start p (k*n) 1) t) (i : Fin k) (j : Fin n) :
    (Words.shared (r := r) front t).mem (p+i.val*n+j.val) =
      .inl (signLayout k n (Words.words p (k*n) 1 t) i j).toNat := by
  let l := finProdFinEquiv (i,j)
  have eq : p+i.val*n+j.val = p+l.val := by
    change _ = p+(j.val+n*i.val)
    ring
  rw [eq,Words.buffer_at gap h l]
  change Sum.inl (β := ℝ) (Words.words p (k*n) 1 t l).val =
    .inl (finTwoEquiv (Words.words p (k*n) 1 t l)).toNat
  generalize Words.words p (k*n) 1 t l = u
  fin_cases u <;> rfl

end MatrixAlgorithms
