import Algorithms.Laplacian.Elimination.Theory.Incidence.Joint
import Algorithms.Machine.Randomness.Online.Tally

/-! Lift a pathwise linear charge to the execution contract. Average
cost uses the first moment. Only the deadline uses draw and scan tails. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact
open RAMLib Online
noncomputable section
variable {n m r k H : ℕ} {α σ : Type} {G : Graph n m} {hr : 0 < r}
    {η δ : ℝ} {src : Online.Source}

structure Plan where
  base : ℕ
  perDraw : ℕ

namespace Plan
variable (p : Plan)
def time (z : Discrete.Result (n+1)) := p.base + p.perDraw*z.1.draws + 7*z.2
def meanTime (n m r : ℕ) := p.base + (p.perDraw+7)*meanBound n m r
def deadline (n m r k : ℕ) := p.base + (p.perDraw+21)*drawLimit n m r k
def calls (z : Discrete.Result (n+1)) := n+2*z.1.draws
def samples (n m r : ℕ) := n+2*meanBound n m r
def loss (n m r k : ℕ) (δ : ℝ) := samples n m r * δ + 3/k

theorem enough {z : Discrete.Result (n+1)} (h : Discrete.Good G r k η z) :
    p.time z ≤ p.deadline n m r k := by
  have hd := Nat.mul_le_mul_left p.perDraw h.2.1
  have hs := h.2.2
  unfold time deadline
  rw [add_mul]
  omega

def price (G : Graph n m) (r k : ℕ) (η δ : ℝ) (v : Score α)
    (f : Discrete.Result (n+1) → ℝ) (z : Discrete.Result (n+1)) :=
  f z + v.bill δ (p.time z) (calls z) + failureIndicator (Discrete.Good G r k η z) * v.risk

theorem bill (v : Score α) (nn : 0 ≤ δ) :
    joint G hr (fun z => v.bill δ (p.time z) (calls z)) ≤
      v.pay (p.meanTime n m r) (2*samples n m r) + samples n m r * δ * v.risk := by
  let fee := 2*v.digit + δ*v.risk
  have pos : 0 ≤ fee := add_nonneg (mul_nonneg (by norm_num) v.digit_nn)
    (mul_nonneg nn v.risk_nn)
  let a := p.base*v.cpu + n*fee
  let b := p.perDraw*v.cpu + 2*fee
  let c := 7*v.cpu
  have hb : 0 ≤ b := add_nonneg (mul_nonneg (Nat.cast_nonneg _) v.cpu_nn)
    (mul_nonneg (by norm_num) pos)
  have hc : 0 ≤ c := mul_nonneg (by norm_num) v.cpu_nn
  refine (joint_mean G hr (a := a) hb hc ?_).trans ?_
  · intro z
    unfold Score.bill Score.pay calls time a b c fee
    push_cast
    exact le_of_eq (by ring)
  unfold meanTime samples Score.pay a b c fee
  push_cast
  exact le_of_eq (by ring)

theorem expected (v : Score α) (nn : 0 ≤ δ) (h : Accuracy n r k η)
    (f : Discrete.Result (n+1) → ℝ) :
    joint G hr (p.price G r k η δ v f) ≤
      joint G hr f + v.pay (p.meanTime n m r) (2*samples n m r) + loss n m r k δ*v.risk := by
  unfold price
  rw [joint_add,joint_add]
  have le := p.bill (G := G) (hr := hr) v nn
  have tail : joint G hr (fun z => failureIndicator (Discrete.Good G r k η z)*v.risk)
      ≤ 3/(k:ℝ)*v.risk := by
    unfold Score.risk
    cases v.deadline <;> simp [joint_good G hr h]
  unfold loss
  linarith

theorem finish {step : σ → Action src σ α} {x : σ} {v : Score α}
    {f : Discrete.Result (n+1) → ℝ} {z : Discrete.Result (n+1)} {u q : ℕ}
    (nn : 0 ≤ δ) (time : u+1 ≤ p.time z) (count : q ≤ calls z)
    {a : α} (halt : step x = .halt a) (pos : 0 ≤ f z) (ok : v.reward (some a) ≤ f z) :
    Tally step v x H (p.deadline n m r k) δ u q (p.price G r k η δ v f z) := by
  let penalty := failureIndicator (Discrete.Good G r k η z) * v.risk
  have np : 0 ≤ penalty := mul_nonneg (by unfold failureIndicator; split <;> simp) v.risk_nn
  have late (hard : v.deadline = true) (short : p.deadline n m r k < u+1) : 1 ≤ f z + penalty := by
    have bad : ¬ Discrete.Good G r k η z := fun e => short.not_ge (time.trans (p.enough e))
    simp [penalty,failureIndicator,bad,Score.risk,hard,pos]
  have endRun := Tally.halt (δ := δ) (H := H) (q := q) halt (add_nonneg pos np)
    (ok.trans (le_add_of_nonneg_right np)) late
  refine endRun.mono le_rfl ?_
  have le : v.bill δ (u+1) q ≤ v.bill δ (p.time z) (calls z) :=
    add_le_add (v.pay_mono time (by omega)) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) nn) v.risk_nn)
  unfold price
  change _ ≤ f z + _ + penalty
  linarith

theorem contract {step : σ → Action src σ α} {x : σ}
    {rep : Discrete.Result (n+1) → α → Prop}
    (nn : 0 ≤ δ) (h : Accuracy n r k η)
    (run : ∀ (v : Score α) (H : ℕ) (f : Discrete.Result (n+1) → ℝ), (∀ z, 0 ≤ f z) →
      (∀ z a, rep z a → v.reward (some a) ≤ f z) →
        Tally step v x H (p.deadline n m r k) δ 0 0 (joint G hr (p.price G r k η δ v f))) :
    Contract step x (joint G hr) rep (p.meanTime n m r) (2*samples n m r)
      (p.deadline n m r k) (loss n m r k δ) := by
  refine ⟨joint_const ..,fun v H f nf ok => ?_⟩
  have b := Budget.run (run v H f nf ok)
  refine b.mono le_rfl (by omega) ?_
  simpa [Score.bill,Score.pay] using p.expected (G := G) (hr := hr) v nn h f

end Plan
end
end GraphAlgorithms.Elim.Incidence.Machine.Exact
