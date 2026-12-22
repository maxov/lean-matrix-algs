import Algorithms.Graph.FairFlow.Theory.Range

/-! Applying the generic capacity window to both kinds of calls. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms.Order
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {G : Network V E} {b : ℕ}

theorem inverse_bits (pos : 0 < b) :
    (inverseRoot b (confidence b b) : ℝ) ≤ 2^(60+5*b) := by
  apply (oracle_scales pos).1.trans
  rw [pow_add,mul_comm 5 b,pow_mul]
  have h : (b : ℝ) ≤ 2^b := by exact_mod_cast (Nat.lt_two_pow_self (n := b)).le
  gcongr

theorem game_accuracy (pos : 0 < b) (k : ℕ) :
    0 < tolerance (gameRounds b k) ∧ tolerance (gameRounds b k) ≤ 1 := by
  have t : (2:ℝ) ≤ gameRounds b k := by exact_mod_cast gameRounds_ge pos k
  unfold tolerance
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by nlinarith)⟩

theorem Input.game_ratio (g : G.Input b) (P : V → V) (A W L : Finset V) :
    let ε := tolerance (gameRounds b (confidence b b))
    let c := G.gameSpokes P A W L ε (conductance b)
    ∀ nn, (G.compact A c nn).Ratio (capacityBits b) := by
  intro ε c nn
  obtain ⟨hp,sm,_⟩ := parameters g.pos (confidence b b)
  obtain ⟨he,le⟩ := game_accuracy g.pos (confidence b b)
  have a := mul_le_mul_of_nonneg_right le hp.le
  have pos : 0 < ε*conductance b/2 := by unfold ε; positivity
  have lo : ε*conductance b ≤ conductance b := by simpa using a
  apply g.compact_ratio pos (by linarith)
    ((game_price g.pos (confidence b b)).le.trans (inverse_bits g.pos))
  have d (v : V) : Window 1 (2^b) (G.rootWeight P A v) := g.degree_window _ _
  have big : (2:ℝ)^b ≤ 2^b+2^b := le_add_of_nonneg_right (by positivity)
  rintro (_|(_|_)) v
  · exact ((d v).scale le_rfl pos.le (by linarith)).enlarge big
  · exact (((d v).mask (v ∈ W \ L)).scale (c := 12*conductance b)
      (by linarith) (by positivity) (by linarith)).enlarge big
  exact (((d v).mask (v ∈ W ∩ L)).scale (by linarith) hp.le (by linarith)).add
    ((d v).scale (c := ε*conductance b) (by linarith) (by linarith) (by linarith))

theorem Input.trim_ratio [DecidableEq E] (g : G.Input b) (P : V → V) (A T : Finset V) :
    let φ := conductance b
    let c := G.trimSpokes P A T (1/(4*2)) φ (φ/16)
    ∀ nn, (G.compact (A \ T) c nn).Ratio (capacityBits b) := by
  intro φ c nn
  obtain ⟨hp,sm,_⟩ := parameters g.pos (confidence b b)
  have pos : 0 < φ/16 := by unfold φ; positivity
  have small : φ/16 ≤ 1 := by unfold φ; linarith
  apply g.compact_ratio pos small
    ((trim_price g.pos (confidence b b)).trans (inverse_bits g.pos))
  have d (U : Finset V) (v : V) : Window 1 (2^b) (G.rootWeight P U v) := g.degree_window _ _
  have big : (2:ℝ)^b ≤ 2^b+2^b := le_add_of_nonneg_right (by positivity)
  rintro (_|(_|_)) v
  · exact ((d _ v).scale le_rfl pos.le small).enlarge big
  · change Window _ _ (G.trimSink P A T φ v)
    unfold trimSink
    rw [← ite_not]
    exact (((d A v).scale (c := 12*conductance b) (by unfold φ; linarith)
      (by positivity) (by linarith)).mask _).enlarge big
  have s := (g.supply_window A T v).scale small zero_le_one le_rfl
  rw [one_mul] at s
  exact s.add ((d A v).scale (c := 1/(4*2)*conductance b) (by unfold φ; linarith)
    (by positivity) (by linarith))

end GraphAlgorithms.Congestion.Network
