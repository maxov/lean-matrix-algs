import GraphAlgorithms.Banked.IncidenceInput

namespace GraphAlgorithms.Elim.Incidence
open RealRAM
noncomputable section
open Finset
variable {n M q m r p : ℕ} {a : Store (n+1)} {v : Fin q → Fin (n+1)}
  (B : Bins)

variable (G : Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i) (hr : 0 < r)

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
