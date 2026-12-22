import Algorithms.Graph.Congestion.Theory.TrimCall

/-! Extract the numerical trim bounds and a residual divergence lower
bound from any 3/2-fair answer on A minus R. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {G : Network V E} {P : V → V} {A R : Finset V} {φ ε γ : ℝ}
  {S : Finset (V ⊕ Option Bool)} {j : E ⊕ Option Bool × V → ℝ}
  {nn : ∀ i v, v ∈ A \ R → 0 ≤ G.trimSpokes P A R ε φ γ i v}

def expanded (A R : Finset V) (S : Finset (V ⊕ Option Bool)) :=
  R ∪ (leaves S ∩ (A \ R))

theorem Fair.trim_bounds
    (h : (G.attach (A \ R) (G.trimSpokes P A R ε φ γ) nn).Fair
      (.inr source) (.inr sink) (3/2) S j)
    (he : 0 ≤ ε) (hp : 0 ≤ φ) :
    G.TrimBounds P A R (expanded A R S) φ ε := by
  let U := A \ R
  let d := G.rootWeight P A
  have nd (v : V) : 0 ≤ d v := G.degree_nonneg _ v
  have ub : ∑ v ∈ U, G.trimSource P A R ε φ v ≤
      (G.induced A).cut R + ε*φ * ∑ v ∈ A, d v := by
    unfold trimSource
    rw [sum_add_distrib,← mul_sum,← G.trimSupply_sum]
    exact add_le_add (sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun v _ _ => G.trimSupply_nonneg _ _ _))
      (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sdiff_subset
        (fun v _ _ => nd v)) (by positivity))
  have b := (h.star_bounds (by norm_num)).trans
    (mul_le_mul_of_nonneg_left ub (by norm_num : (0:ℝ) ≤ 3/2))
  let B := leaves S ∩ U
  have residual : U \ B = U \ leaves S := by ext; simp [B]
  have part : expanded A R S \ R = U ∩ leaves S := by ext; simp [expanded,U]; tauto
  have cut : (G.induced A).cut (expanded A R S) ≤
      (G.induced U).cut (leaves S) + ∑ v ∈ U \ leaves S, G.trimSource P A R ε φ v := by
    change (G.induced A).cut (R ∪ B) ≤ _
    rw [G.restricted_cut]
    change (G.induced U).cut B + (∑ v ∈ U \ B, _) ≤ _
    rw [residual,show (G.induced U).cut B = _ from G.induced_cut_eq U (leaves S)]
    exact add_le_add_right (sum_le_sum fun v _ =>
      le_add_of_nonneg_right (mul_nonneg (mul_nonneg he hp) (nd v))) _
  have sinkEq : (∑ v ∈ U ∩ leaves S, G.trimSink P A R φ v) =
      12*φ * ∑ v ∈ expanded A R S \ R, d v := by
    rw [part,mul_sum]
    exact sum_congr rfl fun v hv => ite_eq_right (mem_sdiff.mp (mem_inter.mp hv).1).2
  change (G.induced U).cut (leaves S) + (∑ v ∈ U \ leaves S, G.trimSource P A R ε φ v)
    + (∑ v ∈ U ∩ leaves S, G.trimSink P A R φ v) ≤ _ at b
  rw [sinkEq] at b
  have nv := mul_nonneg hp (sum_nonneg (s := expanded A R S \ R) fun v _ => nd v)
  have nt := mul_nonneg (mul_nonneg he hp) (sum_nonneg (s := A) fun v _ => nd v)
  have nz := (G.induced A).cut_nonneg R
  have nz' := (G.induced A).cut_nonneg (expanded A R S)
  unfold TrimBounds
  dsimp only
  unfold d at *
  constructor <;> linarith

theorem Fair.trim_gain
    (h : (G.attach (A \ R) (G.trimSpokes P A R ε φ γ) nn).Fair
      (.inr source) (.inr sink) (3/2) S j)
    (hg : 0 ≤ γ) (small : γ ≤ 1/6) (err : 2*γ ≤ ε*φ) :
    let W := A \ expanded A R S
    ∃ f, (G.induced W).Bounded f 1 ∧ ∀ v ∈ W,
      (G.induced A).incident (expanded A R S) v ≤
        2 * (G.induced W).net f v + 24*φ * G.rootWeight P A v := by
  let f := G.starFlow (A \ R) S j
  obtain ⟨bd,gain⟩ := h.star_gain (by norm_num)
  have eq : A \ expanded A R S = (A \ R) \ leaves S := by
    ext; simp [expanded]; tauto
  dsimp only
  rw [eq]
  refine ⟨f,bd,fun v hv => ?_⟩
  have hu := (mem_sdiff.mp hv).1
  have hv' : v ∈ (A \ R) \ (leaves S ∩ (A \ R)) := by grind
  have cut := G.restricted_degree A R (leaves S ∩ (A \ R)) hv'
  have smaller : (G.induced (A \ R)).incident (leaves S ∩ (A \ R)) v ≤
      (G.induced (A \ R)).incident (leaves S) v := by
    have t := (G.induced (A \ R)).induced_incident (A \ R) (leaves S) v
    rw [induced_inter _ (Subset.refl _)] at t
    exact t
  have g := gain v hv
  simp only [trimSpokes,spokes,trimSource,trimSink,
    ite_eq_right (mem_sdiff.mp hu).2] at g
  have z := G.trimSupply_nonneg A R v
  have d : 0 ≤ G.rootWeight P A v := G.degree_nonneg _ _
  have extra := mul_le_mul_of_nonneg_left (G.shrink_root P A R hu) hg
  have m := (G.induced (A \ R)).incident_nonneg (leaves S) v
  unfold expanded
  linarith [mul_nonneg hg d,mul_le_mul_of_nonneg_right small z,mul_le_mul_of_nonneg_right err d]

end GraphAlgorithms.Congestion.Network
