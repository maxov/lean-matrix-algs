import Algorithms.Graph.Congestion.Theory.Oracle

/-! Uniform parameters for all fair calls within a recursive region. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {G : Network V E} {b k : ℕ} {ps : List (V → V)} {A : Finset V}

theorem scaled_boundary (pos : 0 < b) :
    conductance b * (8*depth b+2) ≤ 1 := by
  have d : 1 ≤ (depth b : ℝ) := by exact_mod_cast (by unfold depth; omega : 1 ≤ depth b)
  rw [conductance,one_div,inv_mul_le_iff₀ (by positivity)]
  linarith

theorem game_price (pos : 0 < b) (k : ℕ) :
    1 / (tolerance (gameRounds b k) * conductance b / 2) = inverseRoot b k := by
  have d : 0 < depth b := by unfold depth; omega
  have t : 0 < gameRounds b k := lt_of_lt_of_le (by norm_num) (gameRounds_ge pos k)
  unfold tolerance conductance inverseRoot
  push_cast
  field_simp
  ring

theorem trim_price (pos : 0 < b) (k : ℕ) :
    1 / (conductance b / 16) ≤ inverseRoot b k := by
  rw [← game_price pos]
  have hp := (parameters pos k).1
  have t : (2:ℝ) ≤ gameRounds b k := by exact_mod_cast gameRounds_ge pos k
  have g : 0 < tolerance (gameRounds b k) := by unfold tolerance; positivity
  have le : tolerance (gameRounds b k) ≤ 1/18 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  exact one_div_le_one_div_of_le (by positivity)
    (by linarith [mul_le_mul_of_nonneg_right le hp.le])

private theorem trim_factor {φ κ : ℝ} (hp : 0 < φ) (sm : φ ≤ 1/24)
    (_hk : 0 ≤ κ) (le : φ*(κ+2) ≤ 1) :
    callFactor φ κ (1/(4*2)) (φ/16) ≤ 100 := by
  have z : threshold φ κ ≤ 9 := by unfold threshold; linarith
  have h := mul_le_mul_of_nonneg_left z hp.le
  unfold callFactor trimFactor
  linarith

theorem Input.game_ready (g : G.Input b) (len : ps.length ≤ b)
    (chain : (id :: ps).IsChain (G.Step (alpha b k) (beta b)))
    (flow : G.BoundaryFlow (last id ps) A (8*depth b)) (W L : Finset V) :
    let φ := conductance b
    let ε := tolerance (gameRounds b k)
    let c := G.gameSpokes (last id ps) A W L ε φ
    ∃ nn, G.Ready A c nn ps (oracleQuality b k) ((b+4)*G.regionSize A+3) := by
  let φ := conductance b
  let ε := tolerance (gameRounds b k)
  obtain ⟨hp,sm,_⟩ := parameters g.pos k
  have t : (2:ℝ) ≤ gameRounds b k := by exact_mod_cast gameRounds_ge g.pos k
  have he : 0 < ε := by unfold ε tolerance; positivity
  have le : ε ≤ 1 := (div_le_one (by positivity : (0:ℝ) < 18*(gameRounds b k:ℝ)^2)).mpr
    (by nlinarith)
  have a := mul_le_mul_of_nonneg_right le hp.le
  refine ⟨G.game_nonneg _ _ _ _ he.le hp.le,?_⟩
  apply uniform_ready _ g len chain (Subset.refl _) (by positivity : 0 < ε*conductance b/2)
    (by linarith) (game_price g.pos k).le (fun _ _ => le_rfl)
  intro Q hq x
  apply (flow.game_call he.le le hp.le W L Q hq x).trans
  have paid := mul_le_mul_of_nonneg_right a (show 0 ≤ 8*(depth b:ℝ)+2 by positivity)
  exact mul_le_mul_of_nonneg_right (by linarith [scaled_boundary g.pos]) (G.cut_nonneg _)

theorem Input.trim_ready (g : G.Input b) (len : ps.length ≤ b)
    (chain : (id :: ps).IsChain (G.Step (alpha b k) (beta b)))
    (flow : G.BoundaryFlow (last id ps) A (8*depth b)) (R : Finset V) :
    let φ := conductance b
    let T := G.pruned ps b A R
    let c := G.trimSpokes (last id ps) A T (1/(4*2)) φ (φ/16)
    ∃ nn, G.Ready (A \ T) c nn ps (oracleQuality b k) ((b+4)*G.regionSize A+3) := by
  obtain ⟨hp,sm,_⟩ := parameters g.pos k
  have hg : 0 < conductance b / 16 := by positivity
  have he : (0:ℝ) ≤ 1/(4*2) := by norm_num
  have hk : (0:ℝ) ≤ 8*depth b := by positivity
  dsimp only
  rw [pruned_eq]
  refine ⟨G.trim_nonneg _ _ _ he hp.le hg.le,?_⟩
  apply uniform_ready _ g len chain sdiff_subset hg (by linarith) (trim_price g.pos k)
    (fun _ _ => le_rfl)
  intro Q hq x
  exact (flow.trim_call hp.le hk he hg.le R Q hq x).trans
    (mul_le_mul_of_nonneg_right (trim_factor hp sm hk (scaled_boundary g.pos)) (G.cut_nonneg _))

end GraphAlgorithms.Congestion.Network
