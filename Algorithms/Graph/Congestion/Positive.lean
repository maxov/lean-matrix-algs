import Algorithms.Graph.Congestion.Theory.CompactOracle
import Algorithms.Graph.Congestion.Work

/-! Apply the black-box cost bound of LRW Theorem 5.9 to the compact
network and the actual finite set of tests. No charges are assumed
for solving on a graph with zero-capacity edges. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset SC
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  (G : Network V E) (r : PositiveRoutine) (b C p : ℕ)

open Classical in
def PositiveRoutine.fee : FairFee V := fun qs U c a =>
  if nn : ∀ i v, v ∈ U → 0 ≤ c i v then
    r.cost (G.compact U c nn) (family U (levels id qs)) (hub U source) (hub U sink) a
  else 0

/-- Only require a bound for graphs of the appropriate bit length,
distinct terminals and certified families. -/
def PositiveRoutine.Polynomial :=
  ∀ {X Y : Type} [DecidableEq X] [Fintype X] [Fintype Y] (H : Network X Y)
    (F : Finset (Finset X)) (s t : X) (δ : ℝ) (u v : ℕ),
    Fintype.card X + Fintype.card Y ≤ 2^(b+4) →
    (∀ e, 0 < H.cap e) → s ≠ t → 1 ≤ u → 0 < δ → δ ≤ 1 → 1/δ ≤ v →
    H.CertifiedFamily F u ((∑ S ∈ F, S.card) + Fintype.card Y) →
    r.cost H F s t (1+δ) ≤ C*(b*u*v)^p*((∑ S ∈ F, S.card) + Fintype.card Y)

variable {G b C p r}

private theorem compact_size (g : G.Input b) (U : Finset V) (c : Option Bool → V → ℝ)
    (nn : ∀ i v, v ∈ U → 0 ≤ c i v) :
    Fintype.card ↥(retained U) + Fintype.card ↥(live (G.attach U c nn).cap) ≤ 2^(b+4) := by
  have v : Fintype.card V ≤ 2^b := by
    have h : 4 * Fintype.card V ^ 3 ≤ 2^b := by exact_mod_cast g.size
    have := Nat.le_self_pow (by decide : 3 ≠ 0) (Fintype.card V)
    omega
  have m : 2 * Fintype.card E < 2^b := by
    have h : (Fintype.card E : ℝ) ≤ ∑ e, G.cap e := by
      simpa using sum_le_sum (s := univ) fun e _ => g.unit e
    exact_mod_cast lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)) g.vol
  have reg := G.region_mono (subset_univ U)
  rw [regionSize,regionSize,G.records_total] at reg
  rw [retained_card,Fintype.card_coe,pow_add]
  have := U.card_le_univ
  have := G.attach_size U c nn
  unfold regionSize at *
  omega

theorem PositiveRoutine.Polynomial.polynomialFee (h : r.Polynomial b C p) (g : G.Input b) :
    G.PolynomialFee b (r.fee G) C p := by
  intro qs U c nn N δ K u v ready hu qual pos small inv
  have fam := ready.compact_family
  rw [fee,dite_eq_left nn]
  apply le_trans _ (Nat.mul_le_mul_left _ fam.size)
  apply h _ _ _ _ δ u v (compact_size g U c nn) (core_pos _) (by simp [hub,source,sink])
    hu pos small inv
  exact ⟨le_rfl,fun d bal test => by
    obtain ⟨f,eq,bd⟩ := fam.routes d bal test
    exact ⟨f,eq,bd.mono qual⟩⟩

/-- The generated hierarchy uses the same positive-capacity solver
whose cost is included in the construction trace. -/
theorem Input.positive_run {H D q w : ℕ} (g : G.Input b) (price : r.Polynomial b C p)
    (localBound : H ≤ D*b^q)
    (wide : projectionWidth (Fintype.card V) (Fintype.card E) ≤ w) :
    letI : FairRoutine V E := r.adapter
    let k := confidence b b
    risk (fun t : Tape V b k =>
      G.Approximates (levels id (G.generate b k t).1) (qualityBound b k) ∧
      qualityBound b k ≤ 2^56*(b:ℝ)^7 ∧
      ∃ cost, G.ConstructionRun b k w (r.fee G) H t cost ∧
        cost ≤ workBound b C p D q (Fintype.card V) (Fintype.card E)) ≤ 1/2^b := by
  let _ : FairRoutine V E := r.adapter
  exact g.nearly_linear (price.polynomialFee g) localBound wide

end GraphAlgorithms.Congestion.Network
