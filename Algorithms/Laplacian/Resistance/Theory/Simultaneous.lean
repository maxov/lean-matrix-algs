import Algorithms.Laplacian.Resistance.Theory.Estimate
import Algorithms.Matrix.JohnsonLindenstrauss.Theory

/-!
# Simultaneous resistance estimates

One sign table protects all requested pairs and every accurate solution
table, even if the solver inspects all the signs. The event is over the signs
only. A randomized solver's own failure event is accounted for separately.
-/
namespace GraphAlgorithms.Graph.Resistance
open MatrixAlgorithms SC
noncomputable section
variable {n m r : ℕ} {G : Graph n m} {a : Vec m} {ε δ α : ℝ}

theorem simultaneous {Q : Type} [Fintype Q] (h : G.PositiveConnected) (u v : Q → Fin n)
    (pos : 0 < ε) (small : ε ≤ 1) (hd : 0 < δ)
    (size : JL.rows (Fintype.card Q) (ε/4) δ ≤ r)
    (lower : ∀ e, (1-ε/8)*G.weight e ≤ a e ^ 2)
    (upper : ∀ e, a e ^ 2 ≤ G.weight e)
    (precision : 16 * (m : ℝ) * α^2 ≤ ε^2) :
    risk (fun σ : Fin r → Fin m → Bool => ∀ y : Fin r → Vec n,
      (∀ i, G.Relative (signed G a (σ i)) (y i) α) →
      ∀ q, |estimate y (u q) (v q) - value h (u q) (v q)| ≤
        ε * value h (u q) (v q)) ≤ δ := by
  refine le_trans (risk_mono ?_) (JL.simultaneous_le
    (fun q => gradient G a (voltage h (u q) (v q))) (by positivity) (by linarith) hd size)
  intro σ good y accurate q
  exact estimate_scaled (σ := σ) h _ _ ((JL.rows_pos _ _ _).trans_le size) pos small
    lower upper precision (fun i => accurate i _ (signed_solves h _ a (σ i))) (good q)

/-- An all-pairs oracle on the vertices, including pairs of coincident vertices. -/
theorem all_pairs (h : G.PositiveConnected) (pos : 0 < ε) (small : ε ≤ 1) (hd : 0 < δ)
    (size : JL.rows (n^2) (ε/4) δ ≤ r)
    (precision : 16 * (m : ℝ) * α^2 ≤ ε^2) :
    risk (fun σ : Fin r → Fin m → Bool => ∀ y : Fin r → Vec n,
      (∀ i, G.Relative (demand G (σ i)) (y i) α) →
      ∀ u v, |estimate y u v - value h u v| ≤ ε * value h u v) ≤ δ := by
  have lower (e) : (1-ε/8)*G.weight e ≤ roots G e ^ 2 := by
    rw [roots_sq]
    exact mul_le_of_le_one_left (G.nonneg e) (by linarith)
  simpa only [Prod.forall, demand] using simultaneous (Q := Fin n × Fin n)
    h Prod.fst Prod.snd pos small hd (r := r)
    (by simpa only [Fintype.card_prod, Fintype.card_fin, sq] using size)
    lower (fun e => (roots_sq G e).le) precision

end
end GraphAlgorithms.Graph.Resistance
