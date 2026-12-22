import Algorithms.Graph.Congestion.Theory.Provision
import Algorithms.Graph.Congestion.Theory.Meter

/-! The ratio interpretation of a congestion approximator. Expressing
the estimate by sublevel sets avoids division by zero on closed cuts. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  (G : Network V E)

def Below (ps : List (V → V)) (d : V → ℝ) (r : ℝ) :=
  ∀ P ∈ ps, ∀ x, |∑ v ∈ block P x, d v| ≤ r * G.cut (block P x)

structure Approximates (ps : List (V → V)) (K : ℝ) : Prop where
  lower : ∀ d r, G.Routes d r → G.Below ps d r
  upper : ∀ d r, 0 ≤ r → G.Below ps d r → G.Routes d (r*K)

variable {G} {ps : List (V → V)} {K : ℝ} {b k : ℕ} {xs : List (Finset V)}

theorem approximates_of_unit (h : ∀ d, (∀ P ∈ levels id ps, G.Tests P d) → G.Routes d K) :
    G.Approximates (levels id ps) K := by
  constructor
  · rintro d r ⟨f,rfl,bound⟩ P _ x
    exact bound.cut_le _
  intro d r hr test
  rcases hr.eq_or_lt with eq|pos
  · subst r
    have z (x : V) : d x = 0 := by
      have a := test _ (common_mem id ps) ((common id ps) x)
      have e : block (common id ps) ((common id ps) x) = {x} := by
        ext v
        rw [mem_block,mem_singleton]
        exact ⟨common_finer id ps v x,fun h => by rw [h]⟩
      simpa [e] using a
    refine ⟨0,?_,by simp [Bounded]⟩
    ext v
    simp [net,z]
  let u := fun v => r⁻¹ * d v
  have tests : ∀ P ∈ levels id ps, G.Tests P u := by
    intro P hP x
    unfold u
    rw [← mul_sum,abs_mul,abs_of_pos (inv_pos.mpr pos)]
    exact (inv_mul_le_iff₀ pos).mpr (test P hP x)
  obtain ⟨f,eq,load⟩ := h u tests
  refine ⟨fun e => r * f e,?_,?_⟩
  · rw [net_smul,eq]
    exact funext fun v => mul_inv_cancel_left₀ pos.ne' _
  intro e
  rw [abs_mul,abs_of_pos pos,mul_assoc]
  exact mul_le_mul_of_nonneg_left (load e) pos.le

theorem Build.approximates (h : G.Build b k ps xs) (g : G.Input b) (len : ps.length = b) :
    G.Approximates (levels id ps) (qualityBound b k) :=
  approximates_of_unit fun _ => h.routes g len

/-- The input to Sherman's residual correction. At most δK extra
capacity is needed when the residual is below δ on the family. -/
theorem Approximates.correct (h : G.Approximates ps K) {δ a : ℝ}
    {f : E → ℝ} {d : V → ℝ} (load : G.Bounded f a) (hn : 0 ≤ δ)
    (test : G.Below ps (d-G.net f) δ) : G.Routes d (a+δ*K) := by
  obtain ⟨j,eq,bound⟩ := h.upper _ _ hn test
  exact ⟨f+j,by rw [net_add,eq,add_sub_cancel],load.add bound⟩

variable [FairRoutine V E]

/-- The construction with high probability, all-demand quality, and
the metered work reduction. Both record prices are explicit parameters. -/
theorem Input.approximator (g : G.Input b) :
    let k := confidence b b
    SC.risk (fun t : Tape V b k =>
      let (qs,visits) := G.generate b k t
      let cuts := levels id qs
      G.Build b k qs visits ∧ memberships univ cuts = (b+1) * Fintype.card V ∧
      G.Approximates cuts (qualityBound b k) ∧ qualityBound b k ≤ 2^56*(b:ℝ)^7 ∧
      SC.During (G.advance b k) (G.supplied b k) b ([],[]) t ∧
      ∀ fair localPrice, (visits.map (G.visitBudget b k fair localPrice)).sum ≤
        constructionBudget b k fair localPrice (Fintype.card V) (Fintype.card E)) ≤ 1/2^b := by
  apply le_trans _ (g.provisioned b)
  apply SC.risk_mono
  intro t ok
  have h := ok.2
  have len := generate_length (G := G) (b := b) (c := confidence b b) t
  refine ⟨h,?_,h.approximates g len,
    (quality_bound g.pos).2,ok.1,fun _ _ => h.budget _ _ g len⟩
  simp only [memberships_eq,card_univ,levels_length]
  exact congrArg (fun n => (n+1)*Fintype.card V) len

end GraphAlgorithms.Congestion.Network
