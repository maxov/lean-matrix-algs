import GraphAlgorithms.Banked.IncidenceLaw

namespace GraphAlgorithms.Elim.Incidence
open RealRAM
noncomputable section
open Finset
variable {n M q m r p : ℕ} {a : Store (n+1)} {v : Fin q → Fin (n+1)}
  (B : Bins)

theorem average_neg (hq : q ≤ n+1) (le : a.edges.length ≤ M) (f : Supply (n+1) M → ℝ) :
    average B v hq a le (fun w => - f w) = - average B v hq a le f := by
  induction q generalizing a f with
  | zero => rfl
  | succ q ih =>
    rw [average,average,← neg_div,← sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro t _
    rw [← mul_neg]
    congr 1
    apply ih

theorem average_eq (inj : Function.Injective v) (hq : q ≤ n+1)
    (le : a.edges.length ≤ M) (g : Store (n+1) → ℝ) :
    average B v hq a le (fun w => g (follow w v hq a le)) = Elim.run (univ.image v) a g := by
  refine le_antisymm (average_le B inj hq le _ g (fun _ => le_rfl)) ?_
  have h := average_le B inj hq le (fun w => -(g (follow w v hq a le)))
    (fun z => 0 + (-1) * g z) (by simp)
  rw [average_neg,affine] at h
  simpa using h

variable (G : Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i) (hr : 0 < r)

def trial (f : Supply (n+1) ((m+n)*r) → ℝ) :=
  average B Fin.succ (Nat.le_succ n) (Elim.setup G d pos r hr)
    (split_size (GraphAlgorithms.Schur.grounded G d (fun i => (pos i).le)) r hr) f

/-- Equality of all terminal statistics, including the constant 1. -/
theorem trial_law (g : Store (n+1) → ℝ) :
    trial B G d pos hr (fun w => g (outcome G d pos hr w)) =
      Elim.run (Elim.active n) (Elim.setup G d pos r hr) g :=
  average_eq B (Fin.succ_injective n) _ _ g

variable {b : Vec n} (mem : Supply (n+1) ((m+n)*r) → Memory)
  (ok : ∀ w, Source G d b p r w (mem w))

include ok in
theorem measured_steps :
    trial B G d pos hr (fun w => ((RealRAM.run builder emptyEnv (mem w)).usage.steps : ℝ)) ≤
      expectedTime n m r := by
  refine (average_le B (Fin.succ_injective n) _ _ _ (fun z => (budget n m r z : ℝ))
    ?_).trans (expected_budget G d pos hr)
  intro w
  exact Nat.cast_le.mpr (builder_spec pos hr (ok w)).2.2.2.2

include ok in
theorem measured_cap (limit : ℝ) (hl : 0 < limit) :
    trial B G d pos hr (fun w =>
      if limit ≤ ((RealRAM.run builder emptyEnv (mem w)).usage.steps : ℝ) then (1:ℝ) else 0) ≤
        expectedTime n m r / limit := by
  refine (average_le B (Fin.succ_injective n) _ _ _
    (fun z => if limit ≤ (budget n m r z : ℝ) then (1:ℝ) else 0) ?_).trans
      (budget_cap G d pos hr limit hl)
  intro w
  have tm : ((RealRAM.run builder emptyEnv (mem w)).usage.steps : ℝ) ≤
      (budget n m r (outcome G d pos hr w) : ℝ) :=
    Nat.cast_le.mpr (builder_spec pos hr (ok w)).2.2.2.2
  split
  · rename_i h
    exact le_of_eq (ite_eq_left (h.trans tm)).symm
  split <;> norm_num

end
end GraphAlgorithms.Elim.Incidence
