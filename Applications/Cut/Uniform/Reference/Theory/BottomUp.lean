import Algorithms.Graph.Congestion.Theory.Optimize
import Applications.Cut.Uniform.Routing.Theory.Partitions
import Applications.Cut.Uniform.Reference.Theory.Results

/-! A reference controller with a polylogarithmic round bound, using the
bottom-up hierarchy on the clipped integer graph. The finite optimization
in the reference construction has no near-linear setup guarantee. -/
noncomputable section
namespace UniformCut.Work
open GraphAlgorithms.Congestion Routing.Partitions Sides Observed

def hierarchyDepth (n : ℕ) := 12 * bits n

def hierarchyK (n : ℕ) := quality (hierarchyDepth n + 1) (12 * hierarchyDepth n) 3

theorem hierarchy_budget {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ hierarchyK n ∧ 2 * hierarchyK n ≤ ((bits n ^ 25 : ℕ) : ℝ) ∧
      hierarchyDepth n + 1 ≤ bits n ^ 25 := by
  let w := bits n
  have hw : 2 ≤ w := bits_two hn
  have hh : (2:ℝ) ≤ w := by exact_mod_cast hw
  have big : 2336256 * w^3 ≤ w^25 := by
    calc
      _ ≤ 2^22 * w^3 := Nat.mul_le_mul_right _ (by decide)
      _ ≤ w^22 * w^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw _)
      _ = _ := by rw [← pow_add]
  have hp : (1:ℝ) ≤ (12 * (w:ℝ) + 1)^2 := by nlinarith only [hh]
  have lo : 1 ≤ hierarchyK n := by
    unfold hierarchyK quality hierarchyDepth
    push_cast
    change 1 ≤ 16 * (12 * (w:ℝ)+1)^2 * (12 * (12*w)) * 3
    nlinarith only [hp,hh]
  refine ⟨lo,?_,?_⟩
  · unfold hierarchyK quality hierarchyDepth
    push_cast
    calc
      _ ≤ 2 * (16 * (13 * (w:ℝ))^2 * (12 * (12*w)) * 3) := by
        change 2 * (16 * (12 * (w:ℝ)+1)^2 * (12 * (12*w)) * 3) ≤ _
        gcongr
        linarith only [hh]
      _ = 2336256 * (w:ℝ)^3 := by ring
      _ ≤ _ := by exact_mod_cast big
  have small : w ≤ w^3 := Nat.le_self_pow (by decide) _
  unfold hierarchyDepth
  change 12*w+1 ≤ w^25
  omega

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {vs : List V} {es : List E} {src dst : E → V} {u : E → ℝ} {t : ℝ} {F : Side ℝ vs}

omit [Fintype V] [DecidableEq E] in
theorem rounded_size (g : Graph vs es src dst) (n : 2 ≤ vs.length)
    (cert : Clipping.Certificate vs es src dst u t F) :
    4 * (∑ e, (Rates.natR (Routing.integerCapacity vs es t u e) : ℝ)) <
      2 ^ hierarchyDepth vs.length := by
  have bound (e : E) : (Rates.natR (Routing.integerCapacity vs es t u e) : ℝ) ≤
      (Routing.limit vs es : ℝ) := by
    unfold Rates.natR
    exact_mod_cast (Routing.integer_range cert e).2
  have upper := Finset.sum_le_sum (s := Finset.univ) fun e _ => bound e
  rw [Finset.sum_const,Finset.card_univ,card_eq_length es g.ndE g.allE,nsmul_eq_mul] at upper
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left upper (by norm_num : (0:ℝ) ≤ 4)) ?_
  have h := bits_two n
  have den := cert.length_bound
  suffices 4 * (es.length * Routing.limit vs es) < 2 ^ hierarchyDepth vs.length by exact_mod_cast this
  calc
    _ ≤ 4 * (vs.length^2 * (2 * vs.length^2 * vs.length^6)) := by unfold Routing.limit; gcongr
    _ = 2^3 * vs.length^10 := by ring
    _ ≤ 2^3 * (2^bits vs.length)^10 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (width vs.length).le _)
    _ = 2^(3 + bits vs.length * 10) := by rw [pow_add,pow_mul]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by unfold hierarchyDepth; omega)

/-- No externally supplied cuts or routing hypotheses. The same tests apply
to every balanced demand, independently of the controller's random tape. -/
theorem hierarchy (g : Graph vs es src dst) (n : 2 ≤ vs.length)
    (cert : Clipping.Certificate vs es src dst u t F) :
    ∃ ps : List (V → V), ps.length = hierarchyDepth vs.length ∧
      Routing.Routes vs es (fun e => Rates.natR (Routing.integerCapacity vs es t u e))
        src dst (test (levels id ps) (card_eq_length vs g.ndV g.allV)) (hierarchyK vs.length) := by
  let cap := fun e => (Rates.natR (Routing.integerCapacity vs es t u e) : ℝ)
  have unit (e : E) : 1 ≤ cap e := by
    unfold cap Rates.natR
    exact_mod_cast (Routing.integer_range cert e).1
  let G : GraphAlgorithms.Congestion.Network V E :=
    ⟨src,dst,cap,fun e => zero_le_one.trans (unit e)⟩
  have pos : 0 < hierarchyDepth vs.length := by unfold hierarchyDepth; exact Nat.mul_pos (by decide) (bits_pos _)
  obtain ⟨ps,len,h⟩ := G.exists_approximator pos unit (rounded_size g n cert)
  exact ⟨ps,len,routes _ (G := G) _ g _ h⟩

/-- The bottom-up reference game. The work implication still requires
bounds on setup and individual SDD calls, as in `fast`. -/
theorem bottomUp (g : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst) (hu : ∀ e, 0 < u e)
    (density : es.length ≤ vs.length^2) (c : ℕ) :
    ∃ t F, Clipping.Certificate vs es src dst u t F ∧
    ∃ ps : List (V → V), ps.length = hierarchyDepth vs.length ∧
      let ls := levels id ps
      let K := 2 * hierarchyK vs.length
      limit es (indices ls) K ≤ 5*(bits vs.length^25)^3 ∧
      CertifiedRun g u t F (indices ls) (test ls (card_eq_length vs g.ndV g.allV))
        K (precision vs.length 25 c) c ∧
      CostBound vs es src dst (Clipping.clip vs es t u) (indices ls)
        (List.finRange ls.length) (owner ls) K 25 c := by
  obtain ⟨t,F,cert,_⟩ := RealCut.reference_game g n conn hu density
  obtain ⟨ps,len,h⟩ := hierarchy g n cert
  have size := card_eq_length vs g.ndV g.allV
  obtain ⟨lo,top,num⟩ := hierarchy_budget n
  refine ⟨t,F,cert,ps,len,fast g n conn hu cert _ _ _ (indices_ne (by omega))
    lo _ _ (layout _ size) h 25 c (by decide) top ?_⟩
  simpa [len] using num

end UniformCut.Work
