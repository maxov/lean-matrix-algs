import GraphAlgorithms.Banked.SmoothingRAM

namespace RealRAM.Smoothing
open Matrix GraphAlgorithms.Smoothing
noncomputable section
variable {n m : ℕ} (G : Graph n m)

/-- End-to-end guarantee, including maximum-degree computation,
initialization and all k updates. The true minimizer is absent from RAM. -/
theorem program_error (x : Vec n) (k : ℕ) :
    Hoare program (fun s => G.Stored s ∧ Holds 1 x s ∧ s.nat 0 2 = k)
      (fun t => ∃ y, Holds 2 y t ∧ ∀ f, (∀ z, objective G x f ≤ objective G x z) →
        length₂ (y - f) ≤ (1 - (bound G)⁻¹)^k * length₂ f)
      ((38 + 20*n + 22*m) + k * (14 + 23*n + 40*m)) := by
  rw [← time_eq]
  apply (program_spec G x k).post
  intro t h
  refine ⟨_, h.2.2.1, fun f hf => ?_⟩
  rw [GraphAlgorithms.Electrical.unique G ((minimizer_iff G x f).mp hf)]
  exact geometric G le_rfl x k

end
end RealRAM.Smoothing
