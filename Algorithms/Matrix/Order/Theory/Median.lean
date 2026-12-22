import Algorithms.Matrix.Core.Theory.Types
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-! Upper median of a finite real list, with zero for an empty list. -/
namespace MatrixAlgorithms.Tournament
noncomputable section
variable {n : ℕ}

def middle (x : List ℝ) :=
  let ys := x.mergeSort (fun a b => decide (a ≤ b))
  if h : ys.length / 2 < ys.length then ys[ys.length/2] else 0

theorem sorted_middle {x : Vec n} {π : Equiv.Perm (Fin n)} (pos : 0 < n)
    (h : Monotone (x ∘ π)) : middle (List.ofFn x) = x (π ⟨n/2,by omega⟩) := by
  let ys := (List.ofFn x).mergeSort (fun a b => decide (a ≤ b))
  have sorted : ys.Pairwise (· ≤ ·) := by
    have pair := List.pairwise_mergeSort (le := fun a b : ℝ => decide (a ≤ b))
      (by intro a b c; simp; exact le_trans)
      (by intro a b; simp; exact le_total a b) (List.ofFn x)
    simpa [ys] using pair
  have eq : ys = List.ofFn (x ∘ π) :=
    ((List.mergeSort_perm _ _).trans (π.ofFn_comp_perm x).symm).eq_of_pairwise'
      sorted (List.pairwise_ofFn.mpr (fun _ _ lt => h lt.le))
  unfold middle
  dsimp only
  unfold ys at eq
  rw [eq]
  simp [show n/2 < n by omega]

theorem middle_pair_pair (a b : ℝ) (le : a ≤ b) : middle [a,a,b,b] = b := by
  have h : Monotone (![a,a,b,b] ∘ Equiv.refl (Fin 4)) := by
    intro i j ij
    fin_cases i <;> fin_cases j <;> simp_all
  simpa [List.ofFn_succ] using sorted_middle (by decide) h

end
end MatrixAlgorithms.Tournament
