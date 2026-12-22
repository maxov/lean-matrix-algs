import Algorithms.Laplacian.Factor.LowDegree.Build
import Algorithms.Laplacian.Elimination.Theory.Incidence.LowWork

/-! A deterministic draw bound leaves just the accelerated search cost
in the joint law. Charge all overflows to deadline tests only. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section
variable {n m r k H : ℕ} {α σ : Type} {G : Graph n m} {hr : 0 < r}
    {δ : ℝ} {src : Online.Source}

def calls (n m r k : ℕ) := n*levels n k + 2*Low.limit n m r
def deadline (fixed n m r k : ℕ) := fixed + 7*Low.scans n m r k
def loss (n m r k : ℕ) (δ : ℝ) :=
  calls n m r k * δ + 1/k + n*retryLoss (levels n k)

def invoice (fixed n m r k : ℕ) (δ : ℝ) (v : Score α) (f : Store (n+1) → ℝ)
    (z : Low.Outcome (n+1)) :=
  f z.1 + v.bill δ fixed (calls n m r k) + 7*v.cpu*z.2 +
    v.risk * failureIndicator (z.2 ≤ Low.scans n m r k)

variable {fixed : ℕ} {step : σ → Action src σ α} {x : σ} {v : Score α}

theorem finish {f : Store (n+1) → ℝ} {z : Low.Outcome (n+1)} {u q : ℕ}
    (nn : 0 ≤ δ) (time : u+1 ≤ fixed+7*z.2) (count : q ≤ calls n m r k)
    {a : α} (halt : step x = .halt a) (pos : 0 ≤ f z.1) (ok : v.reward (some a) ≤ f z.1) :
    Tally step v x H (deadline fixed n m r k) δ u q (invoice fixed n m r k δ v f z) := by
  let penalty := v.risk * failureIndicator (z.2 ≤ Low.scans n m r k)
  have np : 0 ≤ penalty := mul_nonneg v.risk_nn (by unfold failureIndicator; split <;> simp)
  have late (hard : v.deadline = true) (short : deadline fixed n m r k < u+1) :
      1 ≤ f z.1 + penalty := by
    have bad : ¬ z.2 ≤ Low.scans n m r k := by unfold deadline at short; omega
    simp [penalty,failureIndicator,bad,Score.risk,hard,pos]
  have stop := Tally.halt (δ := δ) (H := H) (q := q) halt (add_nonneg pos np)
    (ok.trans (le_add_of_nonneg_right np)) late
  refine stop.mono le_rfl ?_
  have le : v.bill δ (u+1) q ≤ v.bill δ (fixed+7*z.2) (calls n m r k) :=
    add_le_add (v.pay_mono time (by omega)) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) nn) v.risk_nn)
  unfold invoice
  change _ ≤ f z.1 + _ + _ + penalty
  unfold Score.bill Score.pay at le ⊢
  push_cast at le ⊢
  linarith

theorem expected (hn : 0 < n) (hk : 0 < k) (f : Store (n+1) → ℝ) :
    Low.trial G hr (invoice fixed n m r k δ v f) + n*(retryLoss (levels n k)*v.risk) ≤
      Low.run (active n) (lapStart G r hr) f +
        v.pay (deadline fixed n m r k) (2*calls n m r k) + loss n m r k δ*v.risk := by
  have time := mul_le_mul_of_nonneg_left (Low.mean_scans G hr k)
    (show 0 ≤ 7*v.cpu from mul_nonneg (by norm_num) v.cpu_nn)
  have late := mul_le_mul_of_nonneg_left (Low.late G hr hn hk) v.risk_nn
  unfold Low.trial at time late ⊢
  unfold invoice
  rw [Low.joint_add,Low.joint_add,Low.joint_add,Low.marginal,Low.joint_const,
    Low.joint_scale,Low.joint_scale]
  unfold deadline loss Score.bill Score.pay
  push_cast
  linarith

theorem contract {rep : Store (n+1) → α → Prop} (hn : 0 < n) (hk : 0 < k)
    (run : ∀ (v : Score α) (H : ℕ) (f : Store (n+1) → ℝ), (∀ z, 0 ≤ f z) →
      (∀ z a, rep z a → v.reward (some a) ≤ f z) →
      Tally step v x H (deadline fixed n m r k) δ 0 0
        (Low.trial G hr (invoice fixed n m r k δ v f) + n*(retryLoss (levels n k)*v.risk))) :
    Contract step x (Low.run (active n) (lapStart G r hr)) rep (deadline fixed n m r k)
      (2*calls n m r k) (deadline fixed n m r k) (loss n m r k δ) := by
  refine ⟨Low.run_const ..,fun v H f nf ok => ?_⟩
  refine (Budget.run (run v H f nf ok)).mono le_rfl (by omega) ?_
  simpa [Score.bill,Score.pay] using
    expected (G := G) (hr := hr) (fixed := fixed) (δ := δ) (v := v) hn hk f

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot
