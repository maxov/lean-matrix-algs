import AlgorithmMath.Graph.Cut.Basic

/-! Greedy coordinate descent for uniform sparsity. A pass visits all
vertices in numerical order and accepts only strict improvements. -/
namespace UniformCut.RAM
open GraphAlgorithms Cut
noncomputable section
variable {n m : ℕ} (G : GraphAlgorithms.Graph n m)

/-- Uniform demand 1/n for each unordered pair. -/
def sparsity (S : Finset (Fin n)) : ℝ :=
  Cut.capacity G S * n / (S.card * ((n:ℝ) - S.card))

namespace Improve

def flip (S : Finset (Fin n)) (i : Fin n) := if i ∈ S then S.erase i else insert i S

@[simp] theorem flip_twice (S : Finset (Fin n)) (i : Fin n) : flip (flip S i) i = S := by
  by_cases h : i ∈ S <;> simp [flip,h]

theorem flip_entry (S : Finset (Fin n)) (i j : Fin n) :
    indicator (flip S i) j = if j = i then 1 - indicator S i else indicator S j := by
  by_cases h : i ∈ S <;> by_cases e : j = i <;> simp [flip,indicator,h,e]

def denom (S : Finset (Fin n)) : ℝ := S.card * ((n:ℝ) - S.card)

theorem valid_iff (S : Finset (Fin n)) : 0 < denom S ↔ Valid S := by
  rw [denom,mul_pos_iff,
    or_iff_left (fun h => (Nat.cast_nonneg S.card).not_gt h.1),sub_pos,Nat.cast_pos,Nat.cast_lt]
  rfl

def prefer (S T : Finset (Fin n)) :=
  if 0 < denom T ∧ sparsity G T < sparsity G S then T else S

def step (S : Finset (Fin n)) (i : ℕ) :=
  if h : i < n then prefer G S (flip S ⟨i,h⟩) else S

def pass (S : Finset (Fin n)) := (List.range n).foldl (step G) S

theorem progress (S : Finset (Fin n)) (i : ℕ) :
    step G S i = S ∨ (Valid (step G S i) ∧ sparsity G (step G S i) < sparsity G S) := by
  unfold step prefer
  split_ifs with h p
  · exact .inr ⟨(valid_iff _).mp p.1,p.2⟩
  all_goals exact .inl rfl

theorem improves {S : Finset (Fin n)} (h : Valid S) (is : List ℕ) :
    Valid (is.foldl (step G) S) ∧ sparsity G (is.foldl (step G) S) ≤ sparsity G S := by
  induction is generalizing S with
  | nil => exact ⟨h,le_rfl⟩
  | cons i is ih =>
    rw [List.foldl_cons]
    rcases progress G S i with eq | ⟨v,lt⟩
    · rw [eq]; exact ih h
    exact ⟨(ih v).1,(ih v).2.trans lt.le⟩

theorem stable {S : Finset (Fin n)} (is : List ℕ)
    (eq : sparsity G S ≤ sparsity G (is.foldl (step G) S)) :
    ∀ i ∈ is, step G S i = S := by
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [List.foldl_cons] at eq
    rcases progress G S i with same | ⟨v,lt⟩
    · rw [same] at eq
      exact fun j hj => (List.mem_cons.mp hj).elim (fun e => e.symm ▸ same) (ih eq j)
    exact False.elim (lt.not_ge (eq.trans (improves G v is).2))

/-- A pass with no decrease certifies optimality among all valid one-vertex moves. -/
theorem local_minimum {S : Finset (Fin n)}
    (eq : sparsity G S ≤ sparsity G (pass G S)) (i : Fin n) (v : Valid (flip S i)) :
    sparsity G S ≤ sparsity G (flip S i) := by
  have same := stable G _ eq i.val (List.mem_range.mpr i.isLt)
  by_contra! lt
  simp only [step,dite_eq_left i.isLt,Fin.eta,prefer,(valid_iff _).mpr v,lt,true_and,ite_true] at same
  exact lt.ne (congrArg (sparsity G) same)

end Improve
end
end UniformCut.RAM
