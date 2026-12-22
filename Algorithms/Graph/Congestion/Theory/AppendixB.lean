import Algorithms.Graph.Congestion.Theory.Trimming

/-! What remains true for the original, unpruned LRW Appendix B call.
The fair answer proves bounds (1)–(3). It supplies a flow in A minus
B, with vertices of R available for transit. Property (4) requires a
flow in A minus (R ∪ B). See AlgorithmTests.Graph.Trimming. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {G : Network V E} {P : V → V} {A R : Finset V} {φ ε γ κ : ℝ}
  {S : Finset (V ⊕ Option Bool)} {j : E ⊕ Option Bool × V → ℝ}

/-- The displayed inequality of Claim B.1. It omits the source and
uses εγ, so it cannot discharge assumption (⋆). -/
theorem BoundaryFlow.displayed {ps : List (V → V)}
    (h : G.BoundaryFlow (last id ps) A κ) (hp : 0 ≤ φ) (he : 0 ≤ ε) (hg : 0 ≤ γ)
    (R : Finset V) {Q} (hq : Q ∈ levels id ps) (x : V) :
    (∑ v ∈ block Q x ∩ A, G.trimSink (last id ps) A R φ v) +
      ε*γ * G.cut (block Q x ∩ A) ≤ max 1 ((12*φ + ε*γ)*(κ+2)) * G.cut (block Q x) := by
  have b := h.compatible (s := fun _ => 0) (t := G.trimSink (last id ps) A R φ)
    (by positivity : 0 ≤ 12*φ) (mul_nonneg he hg) (fun v _ => by
      rw [zero_add,trimSink]
      split
      · exact mul_nonneg (by positivity) (G.degree_nonneg _ v)
      exact le_rfl) Q hq x
  simp only [sum_const_zero,zero_add] at b
  exact b.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (G.cut_nonneg _))

def originalSpokes (G : Network V E) (P : V → V) (A R : Finset V) (ε φ : ℝ) :=
  G.spokes A P (ε*φ/2) (G.trimSource P A R ε φ) (G.trimSink P A R φ)

omit [Fintype V] in
theorem original_nonneg (G : Network V E) (P : V → V) (A R : Finset V)
    (he : 0 ≤ ε) (hp : 0 ≤ φ) : ∀ i v, v ∈ A → 0 ≤ G.originalSpokes P A R ε φ i v := by
  rintro (_|(_|_)) v _
  · exact mul_nonneg (by positivity : 0 ≤ ε*φ/2) (G.degree_nonneg _ v)
  · change 0 ≤ G.trimSink P A R φ v
    unfold trimSink
    split
    · exact le_rfl
    exact mul_nonneg (by positivity) (G.degree_nonneg _ v)
  exact add_nonneg (G.trimSupply_nonneg _ _ _) (mul_nonneg (mul_nonneg he hp) (G.degree_nonneg _ _))

variable {nn : ∀ i v, v ∈ A → 0 ≤ G.originalSpokes P A R ε φ i v}
  (h : (G.attach A (G.originalSpokes P A R ε φ) nn).Fair (.inr source) (.inr sink) (1+ε) S j)
include h

theorem Fair.original_bounds (he : 0 ≤ ε) (small : ε ≤ 1) :
    G.TrimBounds P A R (leaves S ∩ A) φ ε := by
  let d := G.rootWeight P A
  let c := G.originalSpokes P A R ε φ
  have src : (∑ v ∈ A, c source v) =
      (G.induced A).cut R + ε*φ * ∑ v ∈ A, d v := by
    simp only [c,originalSpokes,source,spokes,trimSource,sum_add_distrib,← mul_sum,
      trimSupply_sum,d]
  have snk : (∑ v ∈ A ∩ leaves S, c sink v) =
      12*φ * ∑ v ∈ (leaves S ∩ A) \ R, d v := by
    rw [inter_comm A,show (leaves S ∩ A) \ R = (leaves S ∩ A).filter (· ∉ R) by ext; simp,
      sum_filter,mul_sum]
    apply sum_congr rfl
    intro v _
    by_cases m : v ∈ R <;> simp [c,sink,originalSpokes,spokes,trimSink,m,d]
  have budget := (h.star_bounds (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by linarith : 1+ε ≤ 2)
      (sum_nonneg (s := A) fun v hv => nn source v hv))
  change (G.induced A).cut (leaves S) + (∑ v ∈ A \ leaves S, c source v) +
    (∑ v ∈ A ∩ leaves S, c sink v) ≤ 2 * ∑ v ∈ A, c source v at budget
  have sn : 0 ≤ ∑ v ∈ A \ leaves S, c source v :=
    sum_nonneg fun v hv => nn _ _ (mem_sdiff.mp hv).1
  have tn : 0 ≤ ∑ v ∈ A ∩ leaves S, c sink v :=
    sum_nonneg fun v hv => nn _ _ (mem_inter.mp hv).1
  rw [src,snk] at budget
  rw [snk] at tn
  change (G.induced A).cut _ ≤ 2 * _ + 2*ε*φ * ∑ v ∈ A, d v ∧
    6*φ * (∑ v ∈ (leaves S ∩ A) \ R, d v) ≤ _ + ε*φ * ∑ v ∈ A, d v
  rw [induced_cut_eq]
  constructor <;> linarith [(G.induced A).cut_nonneg (leaves S)]

/-- The original call can deliver via R. No supply is generated
or absorbed at any such transit vertex. -/
theorem Fair.original_transit (he : 0 ≤ ε) (small : ε ≤ 1) (hp : 0 ≤ φ) :
    let B := leaves S ∩ A
    let W := A \ (R ∪ B)
    (G.induced (A \ B)).Absorbs (masked W ((G.induced A).incident (R ∪ B)))
      (masked W (fun v => 24*φ * G.rootWeight P A v)) 2 := by
  let B := leaves S ∩ A
  let W := A \ (R ∪ B)
  let f := G.starFlow A S j
  have eq : A \ B = A \ leaves S := by ext; simp [B]
  dsimp only
  change (G.induced (A \ B)).Absorbs _ _ _
  rw [eq]
  obtain ⟨bd,gain⟩ := h.star_gain (by positivity)
  have sub : W ⊆ A \ leaves S := by rw [← eq]; exact sdiff_subset_sdiff (Subset.refl _) subset_union_right
  refine delivery_on sub hp ⟨f,bd,fun v hv => ?_⟩
  let x := (G.induced A).incident (leaves S) v + G.trimSupply A R v
  let y := (G.induced (A \ leaves S)).net f v + G.trimSink P A R φ v
  let d := G.rootWeight P A v
  have g : (G.induced A).incident (leaves S) v + (G.trimSupply A R v + ε*φ*d) ≤
      (1+ε) * (y + ε*φ/2*d) := gain v hv
  have xn : 0 ≤ x := add_nonneg (incident_nonneg _ _ _) (trimSupply_nonneg _ _ _ _)
  have dn : 0 ≤ d := G.degree_nonneg _ v
  have xy : x ≤ (1+ε)*y := by
    unfold x
    linarith [mul_le_mul_of_nonneg_right small (show 0 ≤ ε*φ*d by positivity)]
  have yn : 0 ≤ y := nonneg_of_mul_nonneg_right (xn.trans xy) (by positivity : 0 < 1+ε)
  have twice : x ≤ 2*y := xy.trans (mul_le_mul_of_nonneg_right (by linarith) yn)
  obtain ⟨ha,hs⟩ := mem_sdiff.mp hv
  have nb : v ∉ B := fun m => hs (mem_inter.mp m).1
  by_cases hr : v ∈ R
  · have no : v ∉ W := fun m => (mem_sdiff.mp m).2 (mem_union_left _ hr)
    unfold W B at no
    simp only [masked,ite_eq_right no,add_zero]
    simpa [y,trimSink,hr] using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) yn
  have ok : v ∈ W := mem_sdiff.mpr ⟨ha,fun m => (mem_union.mp m).elim hr nb⟩
  unfold W B at ok
  simp only [masked,ite_eq_left ok]
  have i := (G.induced A).induced_incident A (leaves S) v
  rw [induced_inter _ (Subset.refl _)] at i
  have cmp : (G.induced A).incident (R ∪ B) v ≤ x := by
    unfold x
    rw [trimSupply,ite_eq_left (mem_sdiff.mpr ⟨ha,hr⟩),add_comm]
    exact (incident_union _ _ _ _).trans (add_le_add_right i _)
  apply (cmp.trans twice).trans
  unfold y
  rw [trimSink,ite_eq_right hr]
  exact le_of_eq (by ring)

theorem Fair.original_mixing (he : 0 ≤ ε) (small : ε ≤ 1) (hp : 0 ≤ φ)
    {c : ℝ} (mix : (G.induced A).Mixing (masked (A \ R) (G.rootWeight P A)) c) :
    let T := R ∪ (leaves S ∩ A)
    (G.induced A).Mixing
      (masked (A \ T) (G.rootWeight P A) + masked (A \ T) ((G.induced A).incident T))
      (2+(1+24*φ)*c) :=
  (h.original_transit he small hp).trim_mixing sdiff_subset hp subset_union_left mix

end GraphAlgorithms.Congestion.Network
