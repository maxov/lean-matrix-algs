import Algorithms.Cut.Uniform.LocalSearch.Theory.Pass
import Algorithms.Foundations.Recursion.TailRec
import Mathlib.Data.Fintype.Powerset

/-! A strictly improving pass decreases the number of cuts below the
incumbent. This exponential bound is for termination, with no enumeration
in the algorithm. -/
namespace UniformCut.RAM.Improve
open GraphAlgorithms Cut
noncomputable section
variable {n m : ℕ} (G : GraphAlgorithms.Graph n m)

def lower (S : Finset (Fin n)) :=
  Finset.univ.filter (fun T : Finset (Fin n) => sparsity G T < sparsity G S)

def search : RAMLib.TailRec (Finset (Fin n)) where
  more S := decide (sparsity G (pass G S) < sparsity G S)
  next := pass G
  rank S := (lower G S).card
  decrease S h := by
    have lt := of_decide_eq_true h
    apply Finset.card_lt_card
    constructor
    · intro T ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Finset.mem_filter.mp ht).2).trans lt⟩
    · intro sub
      have := sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩)
      exact lt_irrefl _ (Finset.mem_filter.mp this).2

theorem rank_bound (S : Finset (Fin n)) : (search G).rank S ≤ 2^n := by
  simpa [search] using (lower G S).card_le_univ

def result := (search G).finish

theorem fixed (S : Finset (Fin n)) : pass G (result G S) = result G S := by
  have stop : ¬ sparsity G (pass G (result G S)) < sparsity G (result G S) :=
    of_decide_eq_false ((search G).stops S)
  have same := stable G (List.range n) (le_of_not_gt stop)
  unfold pass
  generalize List.range n = l at *
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons,same i (by simp)]
    exact ih (fun j hj => same j (List.mem_cons_of_mem _ hj))

theorem correct {S : Finset (Fin n)} (v : Valid S) :
    Valid (result G S) ∧ sparsity G (result G S) ≤ sparsity G S ∧
    ∀ i, Valid (flip (result G S) i) →
      sparsity G (result G S) ≤ sparsity G (flip (result G S) i) := by
  have h := (search G).invariant (fun T => Valid T ∧ sparsity G T ≤ sparsity G S)
    (fun T _ ht => let p := improves G ht.1 (List.range n); ⟨p.1,p.2.trans ht.2⟩) S ⟨v,le_rfl⟩
  exact ⟨h.1,h.2,local_minimum G (by rw [fixed])⟩

end
end UniformCut.RAM.Improve
