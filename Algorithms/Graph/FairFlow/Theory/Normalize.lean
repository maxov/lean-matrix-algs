import Algorithms.Foundations.Sequence.Suborder
import Algorithms.Graph.Congestion.Theory.Reindex
import Algorithms.Graph.FairFlow.Theory.Generate
import Mathlib.Algebra.Order.Floor.Ring

/-! A public entry point for arbitrary finite real-capacity networks.
Delete zeros, then change the unit of capacity to the smallest
positive capacity. Isolated vertices retain their original indices. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms.Order
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  (G : Network V E)

def unitCap :=
  if h : (live G.cap).Nonempty then
    ((live G.cap).image G.cap).min' (h.image _)
  else 1

omit [DecidableEq V] [Fintype V] in
theorem unitCap_pos : 0 < G.unitCap := by
  unfold unitCap
  split
  next h =>
    obtain ⟨e,m,eq⟩ := mem_image.mp ((live G.cap).image G.cap |>.min'_mem (h.image _))
    rw [← eq]
    exact lt_of_le_of_ne (G.nonneg _) ((mem_live _ _).mp m).symm
  exact zero_lt_one

def normalized : Network V ↥(live G.cap) where
  src e := G.src e
  dst e := G.dst e
  cap e := G.cap e / G.unitCap
  nonneg _ := div_nonneg (G.nonneg _) G.unitCap_pos.le

omit [DecidableEq V] [Fintype V] in
theorem normalized_unit (i : ↥(live G.cap)) : 1 ≤ G.normalized.cap i := by
  apply (one_le_div G.unitCap_pos).mpr
  rw [unitCap,dite_eq_left (show (live G.cap).Nonempty from ⟨_,i.property⟩)]
  exact min'_le _ _ (mem_image_of_mem _ i.property)

omit [Fintype V] in
theorem normalized_cut (S : Finset V) : G.normalized.cut S = G.cut S / G.unitCap := by
  have all : G.cut S = ∑ e ∈ live G.cap, |G.cross S e| * G.cap e := by
    symm
    apply sum_subset (subset_univ _)
    intro e _ no
    rw [mem_live,not_ne_iff] at no
    rw [no,mul_zero]
  rw [all,sum_div,← sum_coe_sort]
  apply sum_congr rfl
  intro e _
  exact (mul_div_assoc _ _ _).symm

/-- A uniform change of cut units leaves the approximation factor
unchanged, even when zero edges are inserted or removed. -/
theorem Approximates.rescale {D : Type} [Fintype D] {H : Network V D} {G : Network V E}
    {ps : List (V → V)} {K c : ℝ} (h : G.Approximates ps K) (hk : 0 ≤ K) (hc : 0 ≤ c)
    (equal : ∀ S, H.cut S = c * G.cut S) : H.Approximates ps K := by
  constructor
  · rintro d r ⟨f,rfl,bd⟩ P _ x
    exact bd.cut_le _
  intro d r hr pass
  have below : G.Below ps d (r*c) := by
    intro P mem x
    rw [mul_assoc,← equal]
    exact pass P mem x
  have charge := h.upper d _ (mul_nonneg hr hc) below
  apply (H.routes_iff _ (mul_nonneg hr hk)).mpr
  intro S
  rw [equal,← mul_assoc,mul_right_comm r K c]
  exact (G.routes_iff _ (mul_nonneg (mul_nonneg hr hc) hk)).mp charge S

theorem normalized_approximates {ps : List (V → V)} {K : ℝ} (hk : 0 ≤ K)
    (h : G.normalized.Approximates ps K) : G.Approximates ps K :=
  h.rescale hk G.unitCap_pos.le fun S => by
    rw [G.normalized_cut,mul_div_cancel₀ _ G.unitCap_pos.ne']

theorem normalized_approximates_iff {ps : List (V → V)} {K : ℝ} (hk : 0 ≤ K) :
    G.normalized.Approximates ps K ↔ G.Approximates ps K := by
  refine ⟨G.normalized_approximates hk,fun h => h.rescale hk (inv_nonneg.mpr G.unitCap_pos.le) ?_⟩
  intro S
  rw [G.normalized_cut,div_eq_inv_mul]

def autoBits :=
  (4*Fintype.card V^3 + ⌈2 * ∑ i, G.normalized.cap i⌉₊).log2+1

omit [DecidableEq V] in
theorem normalized_input : G.normalized.Input G.autoBits := by
  have top : 4*Fintype.card V^3 + ⌈2 * ∑ i, G.normalized.cap i⌉₊ < 2^G.autoBits :=
    Nat.lt_log2_self
  refine ⟨Nat.succ_pos _,G.normalized_unit,?_,?_⟩
  · exact_mod_cast (show 4*Fintype.card V^3 ≤ 2^G.autoBits by omega)
  apply (Nat.le_ceil _).trans_lt
  exact_mod_cast (show ⌈2 * ∑ i, G.normalized.cap i⌉₊ < 2^G.autoBits by omega)


def liveOrder [DecidableEq E] (G : Network V E) := RAMLib.Sequence.suborder (Fintype.equivFin E).symm (live G.cap)

/-- Both the hierarchy and later queries see the edges in the physical
order produced by stable deletion of zero capacities. -/
def solverGraph [DecidableEq E] (G : Network V E) := G.normalized.reindex (orderPerm G.liveOrder)

variable [DecidableEq E]

def solverOrder := (Fintype.equivFin ↥(live G.cap)).symm

omit [DecidableEq V] in
theorem solver_input : G.solverGraph.Input G.autoBits :=
  G.normalized_input.reindex (orderPerm G.liveOrder)

theorem solver_approximates {ps : List (V → V)} {K : ℝ} :
    G.solverGraph.Approximates ps K ↔ G.normalized.Approximates ps K :=
  reindex_approximates (orderPerm G.liveOrder)

abbrev Sample (G : Network V E) := Tape V G.autoBits (confidence G.autoBits G.autoBits)

def sampled (t : G.Sample) := G.solverGraph.partitions G.autoBits t

theorem sampled_size (t : G.Sample) :
    memberships univ (G.sampled t) = (G.autoBits+1)*Fintype.card V := by
  simp only [sampled,partitions,memberships_eq,card_univ,levels_length,generate_length]

/-- One family for every demand. The only graph hypotheses are the
finite index types and the nonnegative capacities of a network. -/
theorem sampled_approximator :
    let b := G.autoBits
    let K := qualityBound b (confidence b b)
    SC.risk (fun t : G.Sample =>
      G.solverGraph.computedCalls b t ∧ G.Approximates (G.sampled t) K ∧
        K ≤ 2^56*(b:ℝ)^7) ≤ 1/2^b := by
  have g := G.solver_input
  apply le_trans _ g.computed
  apply SC.risk_mono
  rintro u ⟨ok,_,good,le⟩
  exact ⟨ok,G.normalized_approximates (zero_le_one.trans (quality_bound g.pos).1) (G.solver_approximates.mp good),le⟩

end GraphAlgorithms.Congestion.Network
