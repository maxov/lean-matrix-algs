import Applications.Cut.Uniform.Fixed.Verified

/-! Regression for quantifier order and failure on the actual output.
The same instructions and register bank must work at every dimension. -/
namespace UniformCut.Checks
open GraphAlgorithms RAM

example : ∃ (r : ℕ) (code : RAMLib.Online.Flat.Program r) (D k : ℕ),
    ∀ {n m : ℕ} (G : GraphAlgorithms.Graph n m), 2 ≤ n →
      (∀ e, G.src e ≠ G.dst e) → G.NoParallelEdges → (∀ e, 0 < G.weight e) →
      (∀ S, Cut.Valid S → 0 < Cut.capacity G S) →
      ∃ wide : 2^1 < 2^(D * Work.bits n),
        (Fixed.execute code wide (Fixed.clock k n m) G).expectReal (fun a =>
          a.result.elim 1 (fun y => RAMLib.Random.miss (Fixed.Answer G (D * Work.bits n) y))) ≤
          ((n:ℝ)^3)⁻¹ := by
  obtain ⟨r,code,D,k,h⟩ := Fixed.verified_simple
  refine ⟨r,code,D,k,?_⟩
  intro n m G hn edges distinct pos connected
  obtain ⟨_,wide,_,_,_,_,risk⟩ := h G hn edges distinct pos connected
  exact ⟨wide,risk⟩

end UniformCut.Checks
