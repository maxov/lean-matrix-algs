/- The persistent game over the reals, and the original-capacity guarantee. -/
import Applications.Cut.Uniform.Analysis.Theory.RealSpec
import Applications.Cut.Uniform.Weights.Theory.Persistent
import Applications.Cut.Uniform.Routing.Theory.Basic
import Applications.Cut.Uniform.Analysis.Theory.Singleton

noncomputable section
open UniformCut in
theorem UniformCut.Clipping.Certificate.length_bound {V E : Type} [DecidableEq V]
    {vs : List V} {es : List E} {src dst : E → V} {u : E → ℝ}
    {t : ℝ} {F : Sides.Side ℝ vs} (cert : Clipping.Certificate vs es src dst u t F) :
    es.length ≤ vs.length^2 := by
  have h := cert.density
  simp only [Sides.count, RealCut.count_list] at h
  exact_mod_cast h

namespace UniformCut.RealCut
open CutCertificate Sides Scale

variable {V E I : Type} [DecidableEq V] [DecidableEq E]

/-- A complete history of the game. The last two arguments give the
    number of successful sweeps and the returned cut, respectively. -/
def History (vs : List V) (es : List E) (src dst : E → V) (u : E → ℝ)
    (is : List I) (test : I → Side ℝ vs) (K : ℝ) :=
  Persistent.Run vs es src dst (tests es is) (Persistent.tests vs es src dst u test)
    u (uniform es) (factor vs) (ell vs) K (fun _ => 1) (List.finRange (rounds (tests es is) K))

/-- Use a specified minimum as the incumbent. -/
theorem single_game_of_best (vs : List V) (es : List E) (src dst : E → V)
    (u : E → ℝ) (is : List I) (test : I → Side ℝ vs) (K : ℝ)
    (g : Graph vs es src dst) (n : 2 ≤ vs.length) (conn : Network.Connected es src dst)
    (hu : ∀ e, 0 < u e) (hK : 1 ≤ K)
    (i : I) (best : ∀ j, value vs es u src dst (test i) ≤ value vs es u src dst (test j))
    (allI : ∀ i, i ∈ is)
    (cover : ∀ S : Side ℝ vs, Covers vs (Start.cut vs es u src dst S)
        (fun i => Start.cut vs es u src dst (test i)) K) :
    (∃ m Z, History vs es src dst u is test K (test i) m Z) ∧
    ∀ m Z, History vs es src dst u is test K (test i) m Z →
      m < fuel K ∧ (2:ℝ)^m ≤ K ∧
        ∀ Y, value vs es u src dst Z ≤ 8528 * factor vs * value vs es u src dst Y := by
  have someV : vs ≠ [] := List.length_pos_iff.mp (by omega)
  obtain ⟨a,_⟩ := List.exists_mem_of_ne_nil vs someV
  obtain ⟨e,he,_⟩ := incident g conn n a
  have someE : es ≠ [] := List.ne_nil_of_mem he
  obtain ⟨par,hA⟩ := bounds vs n
  have sch := schedule vs es is K someE g.allE allI hK
  have bud : K < (2:ℝ) ^ fuel K :=
    Nat.find_spec (pow_unbounded_of_one_lt K (show (1:ℝ) < 2 by norm_num))
  exact Persistent.persistent_of_best (test := test) g par conn (incident g conn n) sch hu hA hK
    i best cover _ bud

/-- The same weights are used on both sides of every change of scale.
    There is an accepting history and every accepting history is good. -/
theorem single_game (vs : List V) (es : List E) (src dst : E → V)
    (u : E → ℝ) (is : List I) (test : I → Side ℝ vs) (K : ℝ)
    (g : Graph vs es src dst) (n : 2 ≤ vs.length) (conn : Network.Connected es src dst)
    (hu : ∀ e, 0 < u e) (hK : 1 ≤ K)
    (ne : is ≠ []) (allI : ∀ i, i ∈ is)
    (cover : ∀ S : Side ℝ vs, Covers vs (Start.cut vs es u src dst S)
        (fun i => Start.cut vs es u src dst (test i)) K) :
    ∃ i, (∀ j, value vs es u src dst (test i) ≤ value vs es u src dst (test j)) ∧
    (∃ m Z, History vs es src dst u is test K (test i) m Z) ∧
    ∀ m Z, History vs es src dst u is test K (test i) m Z →
      m < fuel K ∧ (2:ℝ)^m ≤ K ∧
        ∀ Y, value vs es u src dst Z ≤ 8528 * factor vs * value vs es u src dst Y := by
  obtain ⟨i,best,_⟩ := Start.initial g conn hu is test K ne allI hK cover
  exact ⟨i,best,single_game_of_best vs es src dst u is test K g n conn hu hK i best allI cover⟩

/-- Give each unordered pair demand 1/n. -/
def sparsity (vs : List V) (es : List E) (u : E → ℝ) (src dst : E → V)
    (S : Side ℝ vs) : ℝ :=
  cost es u src dst S.val * count ℝ vs /
    (count ℝ S.val * (count ℝ vs - count ℝ S.val))

omit [DecidableEq E] in
theorem pair_comparison {vs : List V} {es : List E} {src dst : E → V} {u : E → ℝ}
    (g : Graph vs es src dst) (conn : Network.Connected es src dst)
    (hu : ∀ e, 0 < u e) (S : Side ℝ vs) :
    value vs es u src dst S ≤ sparsity vs es u src dst S ∧
    sparsity vs es u src dst S ≤ 2 * value vs es u src dst S := by
  have p := S.property.2
  have l := bal_le_left ℝ vs S.val
  have r := bal_le_right ℝ vs S.val
  have h : 0 < count ℝ vs - bal ℝ vs S.val := by linarith
  have split : count ℝ S.val * (count ℝ vs - count ℝ S.val) =
      bal ℝ vs S.val * (count ℝ vs - bal ℝ vs S.val) := by
    unfold bal
    split_ifs <;> ring
  have id : sparsity vs es u src dst S =
      value vs es u src dst S * (count ℝ vs / (count ℝ vs - bal ℝ vs S.val)) := by
    unfold sparsity value
    rw [split, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
    ring
  have low : 1 ≤ count ℝ vs / (count ℝ vs - bal ℝ vs S.val) :=
    (le_div_iff₀ h).mpr (by linarith)
  have high : count ℝ vs / (count ℝ vs - bal ℝ vs S.val) ≤ 2 :=
    (div_le_iff₀ h).mpr (by linarith)
  have pos := (value_pos g conn hu S).le
  rw [id]
  constructor
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left low pos
  · exact (mul_le_mul_of_nonneg_left high pos).trans_eq (mul_comm _ _)

def loss (vs : List V) : ℝ := (1 + ((count ℝ vs)^3)⁻¹) * (8528 * factor vs)

/-- Simultaneous guarantees for expansion and for uniform pair demands. -/
def Accurate (vs : List V) (es : List E) (src dst : E → V) (u : E → ℝ)
    (Z : Side ℝ vs) : Prop :=
  ∀ S : Side ℝ vs, value vs es u src dst Z ≤ loss vs * value vs es u src dst S ∧
    sparsity vs es u src dst Z ≤ 2 * loss vs * sparsity vs es u src dst S

variable {vs : List V} {es : List E} {src dst : E → V} {u : E → ℝ}
  {t : ℝ} {F : Side ℝ vs}

omit [DecidableEq E] in
/-- Back on the original graph, compare the incumbent with the fallback. -/
theorem original (g : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst) (hu : ∀ e, 0 < u e)
    (cert : Clipping.Certificate vs es src dst u t F) (Z : Side ℝ vs)
    (good : ∀ Y, value vs es (Clipping.clip vs es t u) src dst Z ≤
      8528 * factor vs * value vs es (Clipping.clip vs es t u) src dst Y) :
    Accurate vs es src dst u (Clipping.choose vs es src dst u Z F) := by
  have pos := (bounds vs n).1.apos
  have hf : 0 ≤ 8528 * factor vs := mul_nonneg (by norm_num) pos.le
  have np : 0 < count ℝ vs := (bounds vs n).1.vertices
  have loss_nn : 0 ≤ loss vs := by unfold loss; positivity
  intro S
  have step : value vs es u src dst (Clipping.choose vs es src dst u Z F) ≤
      loss vs * value vs es u src dst S := Clipping.transfer g cert hu Z _ hf good S
  refine ⟨step, (pair_comparison g conn hu _).2.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (step.trans (mul_le_mul_of_nonneg_left (pair_comparison g conn hu S).1 loss_nn))
    (by norm_num)

/-- The guarantee includes a starting cut, an actual legal history, a bound
    on the number of sweeps and a uniform estimate for all possible outputs. -/
def Certified (vs : List V) (es : List E) (src dst : E → V) (u : E → ℝ)
    (t : ℝ) (F : Side ℝ vs) (is : List I) (test : I → Side ℝ vs) (K : ℝ) : Prop :=
  ∃ i, (∀ j, value vs es (Clipping.clip vs es t u) src dst (test i) ≤
      value vs es (Clipping.clip vs es t u) src dst (test j)) ∧
    (∃ m Z, History vs es src dst (Clipping.clip vs es t u) is test K (test i) m Z) ∧
    ∀ m Z, History vs es src dst (Clipping.clip vs es t u) is test K (test i) m Z →
      m < fuel K ∧ (2:ℝ)^m ≤ K ∧
        Accurate vs es src dst u (Clipping.choose vs es src dst u Z F)

theorem from_cover (g : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst) (hu : ∀ e, 0 < u e)
    (cert : Clipping.Certificate vs es src dst u t F)
    (is : List I) (test : I → Side ℝ vs) (K : ℝ)
    (ne : is ≠ []) (allI : ∀ i, i ∈ is) (hK : 1 ≤ K)
    (cov : ∀ S : Side ℝ vs, Covers vs (Start.cut vs es (Clipping.clip vs es t u) src dst S)
      (fun i => Start.cut vs es (Clipping.clip vs es t u) src dst (test i)) K) :
    Certified vs es src dst u t F is test K := by
  obtain ⟨i,best,ex,all⟩ := single_game vs es src dst _ is test K g n conn
    (Clipping.positive cert) hK ne allI cov
  refine ⟨i,best,ex,?_⟩
  intro m Z run
  obtain ⟨budget,steps,good⟩ := all m Z run
  exact ⟨budget,steps,original g n conn hu cert Z good⟩

/-- A routing guarantee on bounded integer capacities suffices for the game.
    All final comparisons are on the original graph. -/
theorem from_routing (g : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst) (hu : ∀ e, 0 < u e)
    (cert : Clipping.Certificate vs es src dst u t F)
    (is : List I) (test : I → Side ℝ vs) (K : ℝ)
    (ne : is ≠ []) (allI : ∀ i, i ∈ is) (hK : 1 ≤ K)
    (route : Routing.Routes vs es (fun e => Rates.natR (Routing.integerCapacity vs es t u e))
      src dst test K) :
    Certified vs es src dst u t F is test (2*K) := by
  have cov := Routing.clipped g conn cert is ne allI (show 0 ≤ K by linarith) route
  exact from_cover g n conn hu cert is test (2*K) ne allI (by linarith) cov

/-- A self-contained reference version without any routing or coverage
    hypothesis. Its deliberately large K makes it unsuitable for fast use. -/
theorem reference_game (g : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst) (hu : ∀ e, 0 < u e)
    (density : es.length ≤ vs.length ^ 2) :
    ∃ t F, Clipping.Certificate vs es src dst u t F ∧
      Certified vs es src dst u t F vs (singleton vs n) (singletonK vs es) := by
  have ne : vs ≠ [] := List.length_pos_iff.mp (by omega)
  obtain ⟨a,_⟩ := List.exists_mem_of_ne_nil vs ne
  have bound : count ℝ es ≤ (count ℝ vs)^2 := by
    unfold count
    rw [count_list, count_list]
    exact_mod_cast density
  obtain ⟨t,F,cert⟩ := Clipping.exists_certificate g conn hu bound (singleton vs n a)
  exact ⟨t,F,cert,from_cover g n conn hu cert vs (singleton vs n) (singletonK vs es)
    ne g.allV (singletonK_ge vs es) (singleton_cover g n conn cert)⟩

end UniformCut.RealCut
