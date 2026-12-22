module
public import Algorithms.Machine.Randomness.Online.Uniform
import CslibFrontier.Languages.Probabilistic.SupportEval
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Public execution contract. A witness in the mathematical distribution
can differ from the concrete machine output (for example, a position
versus the value stored there). The timeout clock is independent of the
mean instruction and digit bounds. -/
@[expose] public section
namespace RAMLib.Online
open Cslib Filter Topology
noncomputable section

variable {σ α β : Type} {s : Source}

structure Contract (step : σ → Action s σ α) (x : σ) (law : (β → ℝ) → ℝ)
    (rep : β → α → Prop) (time digits deadline : ℕ) (loss : ℝ) : Prop where
  zero : law (fun _ => 0) = 0
  bound : ∀ (v : Score α) (H : ℕ) (f : β → ℝ), (∀ i, 0 ≤ f i) →
    (∀ i a, rep i a → v.reward (some a) ≤ f i) →
      Bound step v x H deadline (law f + v.pay time digits + loss * v.risk)

namespace Contract

variable {step : σ → Action s σ α} {x : σ} {law : (β → ℝ) → ℝ}
    {rep : β → α → Prop} {T Q B : ℕ} {δ : ℝ}
    (c : Contract step x law rep T Q B δ)

include c

theorem mean_time : AverageTime step x T := by
  intro t
  have h := (c.bound .time t (fun _ => 0) (fun _ => le_rfl)
    (fun _ _ _ => le_rfl)).le t le_rfl (by simp [Score.time])
  rw [c.zero,Score.cost,show Score.time.eval (α := α) = _ from funext Score.time_eval] at h
  simpa [Score.pay,Score.risk,Score.time] using h

theorem terminates : AlmostSure step x := c.mean_time.terminates

theorem mean_draws (t : ℕ) :
    (run step t x).expectReal (fun a => (a.draws:ℝ)) ≤ Q := by
  have h := (c.bound .requests t (fun _ => 0) (fun _ => le_rfl)
    (fun _ _ _ => le_rfl)).le t le_rfl (by simp [Score.requests])
  rw [c.zero,Score.cost,show Score.requests.eval (α := α) = _ from funext Score.requests_eval] at h
  simpa [Score.pay,Score.risk,Score.requests] using h

theorem mean_queries (t : ℕ) :
    (Meter.record (run step t x) 0).expectReal (fun z => (z.2:ℝ)) ≤ ↑(Q*s.calls) := by
  refine (mean_calls step t x).trans ?_
  simp only [Nat.cast_mul,mul_comm _ (s.calls:ℝ),ProbComp.expectReal_mul_left]
  exact mul_le_mul_of_nonneg_left (c.mean_draws t) (Nat.cast_nonneg _)

theorem completed (f : β → ℝ) (g : α → ℝ) (nn : ∀ i, 0 ≤ f i)
    (h : ∀ i a, rep i a → g a ≤ f i) (t : ℕ) :
    (run step t x).expectReal (observed g) ≤ law f := by
  have b := (c.bound (.test g) t f nn h).le t le_rfl (by simp [Score.test])
  rw [Score.cost,show (Score.test g).eval = _ from funext (Score.test_eval g)] at b
  simpa [Score.test,Score.pay,Score.risk] using b

theorem exact_law (f : β → ℝ) (g : α → ℝ) (nn : ∀ i, 0 ≤ f i) (hi : ∀ i, f i ≤ 1)
    (comp : law (fun i => 1-f i) = 1-law f)
    (h : ∀ i a, rep i a → g a = f i) :
    Tendsto (fun t => (run step t x).expectReal (observed g)) atTop (𝓝 (law f)) := by
  apply c.mean_time.exact_law g _ (c.completed f g nn (fun i a ha => (h i a ha).le))
  rw [← comp]
  exact c.completed _ _ (fun i => sub_nonneg.mpr (hi i))
    (fun i a ha => le_of_eq (by rw [h i a ha]))

theorem deadline (f : β → ℝ) (g : α → ℝ) (nn : ∀ i, 0 ≤ f i) (hi : ∀ a, g a ≤ 1)
    (h : ∀ i a, rep i a → g a ≤ f i) (t : ℕ) (budget : B ≤ t) :
    (run step t x).expectReal (fun a => a.result.elim 1 g) ≤ law f + δ := by
  have b := (c.bound (.timed g hi) t f nn h).le t le_rfl (fun _ => budget)
  have e : (Score.timed g hi).eval = fun a => a.result.elim 1 g := by
    funext a; simp [Score.timed,Score.eval,Score.pay]
  rw [Score.cost,e] at b
  simpa [Score.timed,Score.pay,Score.risk] using b

theorem bounded (f : β → ℝ) (g : α → ℝ) (nn : ∀ i, 0 ≤ f i) (hi : ∀ a, g a ≤ 1)
    (h : ∀ i a, rep i a → g a ≤ f i) (fallback : α) :
    (resolve fallback <$> run step B x).expectReal g ≤ law f + δ := by
  rw [ProbComp.expectReal_map]
  refine (ProbComp.expectReal_mono_on_support ?_).trans (c.deadline f g nn hi h B le_rfl)
  intro a _
  cases e : a.result <;> simp [resolve,e,hi]

theorem support {a : α} {t : ℕ} {z : Trace α}
    (hz : z ∈ (run step t x).support) (e : z.result = some a) : ∃ i, rep i a := by
  classical
  by_contra h
  let g (b : α) : ℝ := if b = a then 1 else 0
  have le := c.completed (fun _ => 0) g (fun _ => le_rfl)
    (fun i b hb => by simp [g,show b ≠ a from fun eq => h ⟨i,eq ▸ hb⟩]) t
  obtain ⟨u,hmem⟩ := (ProbComp.support_finite (run step t x)).exists_finset
  have hu := fun y => (hmem y).mpr
  rw [c.zero,ProbComp.expectReal_eq_finset_sum _ u hu] at le
  refine le.not_gt (Finset.sum_pos' (fun y _ => mul_nonneg ENNReal.toReal_nonneg ?_)
    ⟨z,hu z hz,?_⟩)
  · unfold observed
    cases y.result <;> simp [g]
    split <;> norm_num
  · rw [observed,e]
    simp only [Option.elim_some,g,ite_true,mul_one]
    rw [← ProbComp.support_eval] at hz
    exact ENNReal.toReal_pos hz (PMF.apply_ne_top _ _)

theorem well_formed (P : α → Prop) (fallback : α) (ok : P fallback)
    (valid : ∀ i a, rep i a → P a) (t : ℕ) :
    ∀ a ∈ (resolve fallback <$> run step t x).support, P a := by
  intro a ha
  supp_cases ha with ⟨b,hb,rfl⟩
  cases e : b.result with
  | none => simpa [resolve,e] using ok
  | some a =>
    obtain ⟨i,hi⟩ := c.support hb e
    simpa [resolve,e] using valid i a hi

/-- Signed observables, for example an unbiased estimator. Only the
mathematical outputs have to be bounded. -/
theorem expectation (f : β → ℝ) (g : α → ℝ) (M : ℝ) (cap : ∀ i, |f i| ≤ M)
    (plus : law (fun i => M + f i) = M + law f)
    (minus : law (fun i => M - f i) = M - law f)
    (h : ∀ i a, rep i a → g a = f i) :
    Tendsto (fun t => (run step t x).expectReal (observed g)) atTop (𝓝 (law f)) := by
  have err : Tendsto (fun t => M * (run step t x).expectReal unfinished) atTop (𝓝 0) := by
    simpa using c.terminates.const_mul M
  have up := tendsto_const_nhds (x := law f) |>.add err
  have lo := tendsto_const_nhds (x := law f) |>.sub err
  rw [add_zero] at up
  rw [sub_zero] at lo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo up ?_ ?_
  · intro t
    have le := c.completed (fun i => M - f i) (fun a => M - g a)
      (fun i => sub_nonneg.mpr (abs_le.mp (cap i)).2) (fun i a e => by rw [h i a e]) t
    have eq : observed (fun a => M - g a) =
        fun z => M - M * unfinished z - observed g z := by
      funext z; cases e : z.result <;> simp [e,observed,unfinished]
    rw [eq,minus,ProbComp.expectReal_sub,ProbComp.expectReal_sub,ProbComp.expectReal_const,
      ProbComp.expectReal_mul_left] at le
    linarith
  · intro t
    have le := c.completed (fun i => M + f i) (fun a => M + g a)
      (fun i => by linarith [(abs_le.mp (cap i)).1]) (fun i a e => by rw [h i a e]) t
    have eq : observed (fun a => M + g a) =
        fun z => M - M * unfinished z + observed g z := by
      funext z; cases e : z.result <;> simp [e,observed,unfinished]
    rw [eq,plus,ProbComp.expectReal_add,ProbComp.expectReal_sub,ProbComp.expectReal_const,
      ProbComp.expectReal_mul_left] at le
    linarith

end Contract

open Flat GenericRAM.Algebraic

theorem Flat.Block.halt {r : ℕ} (a : Block r) (out : Fin r) {x : Data r}
    (fit : a.size < 2^s.width) (valid : real.validMove s.width (x.regs out) = true) :
    step s (a.program out) (a.size,x) = .halt (x.regs out,x) :=
  Flat.halt (by simp [Block.program]) fit valid

theorem Uniform.contract {d : ℕ} {x : Data 24} (h : Input s d x) (fit : sample.size < 2^s.width) :
    Contract (step s (sample.program 8)) (0,x) (Random.mean (α := Fin d))
      (fun i a => a = (.inl i.val,state x d (2^s.bits) i.val))
      (2*s.cost+14) 2 (s.cost+11) (d/(↑(2^s.bits:ℕ):ℝ)) := by
  let : NeZero d := ⟨h.pos.ne'⟩
  refine ⟨Random.mean_const _,fun v H f nn ok => ?_⟩
  have done (j : Fin d) : Bound (step s (sample.program 8)) v
      (0+sample.size,state x d (2^s.bits) j.val) H 1 (v.pay 1 0 + f j) := by
    rw [zero_add]
    have room := h.room
    have wide := s.fits
    apply Bound.halt (sample.halt 8 fit ?_) (nn j) (ok j _ rfl)
    change decide (j.val < 2^s.width) = true
    exact decide_eq_true (by omega)
  have b := Uniform.apply h (.top _ _ fit) _ done
  refine b.mono le_rfl (by omega) ?_
  rw [Random.mean_add,Random.mean_const]
  unfold loss Score.pay
  push_cast
  exact le_of_eq (by ring)

end
end RAMLib.Online
