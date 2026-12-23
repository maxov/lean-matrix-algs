import Applications.Cut.Uniform.Solver.Sampled

/-! A finite trial includes both setup and a solve. One event certifies
every right-hand side. Work and error may be arbitrarily correlated. -/
namespace UniformCut.RAM
noncomputable section
open MatrixAlgorithms MatrixAlgorithms.SparseFactor GraphAlgorithms GraphAlgorithms.Elim
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open GraphAlgorithms.Elim.Incidence
variable {n m r k : ℕ} (G : GraphAlgorithms.Graph n m) {d : Vec n} {L D W : ℝ}

def drawAllowance (n m r : ℕ) := 2 * (m+n) * r * (1 + Nat.clog 2 n)

def allowance (n m r p : ℕ) :=
  let q := drawAllowance n m r
  Machine.fixed n m r + (rate ((m+n)*r) + 109) * q + queryTime n m q p

theorem mean_bill (pos : ∀ i, 0 < d i) (hr : 0 < r) (p : ℕ) :
    GraphAlgorithms.Elim.run (active n) (GraphAlgorithms.Elim.setup G d pos r hr)
      (fun z => (bill n m r p z : ℝ)) ≤ (allowance n m r p : ℝ) := by
  have draw := (expected_setup (GraphAlgorithms.Schur.grounded G d (fun i => (pos i).le)) r hr (active n)).1
  rw [active_card] at draw
  let f := fun z : Store (n+1) => (z.draws : ℝ)
  have query : GraphAlgorithms.Elim.run (active n) (GraphAlgorithms.Elim.setup G d pos r hr)
      (fun z => (queryTime n m z.draws p : ℝ)) ≤ (queryTime n m (drawAllowance n m r) p : ℝ) := by
    have eq : (fun z : Store (n+1) => (queryTime n m z.draws p : ℝ)) =
        (fun z => (queryTime n m 0 p : ℝ) + (4*p*34:ℝ) * f z) := by
      funext z
      unfold queryTime Refinement.cost Refinement.stepCost f
      push_cast
      ring
    rw [eq,affine]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left draw (by positivity))).trans ?_
    apply le_of_eq
    unfold queryTime Refinement.cost Refinement.stepCost drawAllowance
    push_cast
    ring
  simp only [bill,Nat.cast_add,run_add]
  refine (add_le_add (Machine.expected_budget G d pos hr) query).trans (le_of_eq ?_)
  unfold Machine.expectedTime allowance drawAllowance
  push_cast
  ring

def Solves (G : GraphAlgorithms.Graph n m) (d : Vec n) (p r limit : ℕ)
    (w : Incidence.Supply (n+1) ((m+n)*r)) :=
  ∃ (pos : ∀ i, 0 < d i) (hr : 0 < r),
    Accurate (system G d) (outcome G d pos hr w) ∧
    bill n m r p (outcome G d pos hr w) ≤ limit ∧
    ∀ rhs, Solved (Machine.request G d pos hr rhs p w) limit

theorem solves_of_accurate (box : SDD.Bounds d G.weight L D W) (hr : 0 < r)
    (p limit : ℕ) (w : Incidence.Supply (n+1) ((m+n)*r))
    (good : Accurate (system G d) (Incidence.outcome G d box.pos hr w))
    (cost : bill n m r p (Incidence.outcome G d box.pos hr w) ≤ limit) :
    Solves G d p r limit w := by
  refine ⟨box.pos,hr,good,cost,?_⟩
  intro rhs v hw
  obtain ⟨E,eq,solver⟩ := sampled_solve G box hr w rhs p
  obtain ⟨y,j,run,le,approx⟩ := solver ((accurate_iff eq).mp good) v hw
  exact ⟨y,j,run,le.trans cost,approx⟩

private theorem charge_failure {P Q : Prop} {c limit : ℕ} (pos : 0 < limit)
    (succeeds : P → c ≤ limit → Q) :
    failureIndicator Q ≤ failureIndicator P + (1 / (limit:ℝ)) * c := by
  have nn : 0 ≤ (1 / (limit:ℝ)) * c := by positivity
  by_cases h : P
  · by_cases le : c ≤ limit
    · simpa [failureIndicator,h,succeeds h le] using nn
    have over : 1 ≤ (1 / (limit:ℝ)) * c := by
      rw [one_div,inv_mul_eq_div,one_le_div (by positivity)]
      exact_mod_cast (not_le.mp le).le
    unfold failureIndicator
    split_ifs <;> linarith
  unfold failureIndicator
  split_ifs <;> linarith

theorem solve_failure (B : Incidence.Bins) (box : SDD.Bounds d G.weight L D W)
    (hr : 0 < r) (p limit : ℕ) (pos : 0 < limit) :
    Incidence.trial B G d box.pos hr (fun w => failureIndicator (Solves G d p r limit w)) ≤
      risk n r + (allowance n m r p : ℝ) / limit := by
  let bad := fun z : Store (n+1) => failureIndicator (Accurate (system G d) z)
  let work := fun z : Store (n+1) => (bill n m r p z : ℝ)
  refine (Incidence.average_le B (Fin.succ_injective n) _ _ _
    (fun z => bad z + (1 / (limit:ℝ)) * work z) ?_).trans ?_
  · intro w
    exact charge_failure pos (solves_of_accurate G box hr p limit w)
  rw [run_add,run_scale]
  refine add_le_add (spectral_failure G d box.pos hr) ?_
  rw [one_div,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (mean_bill G box.pos hr p) (by positivity)

def trialLimit (n m k p : ℕ) := k * allowance n m (replication n k) p

/-- Split sufficiently for spectral failure at most 1/k and allow k times
the mean budget. With probability at least 1-2/k, this one command both
finishes within the limit and achieves the required relative accuracy. -/
theorem sampled_trial (B : Incidence.Bins) (box : SDD.Bounds d G.weight L D W)
    (hk : 0 < k) (p : ℕ) :
    Incidence.trial B G d box.pos (replication_pos n hk)
      (fun w => failureIndicator (Solves G d p (replication n k) (trialLimit n m k p) w)) ≤
        2 / (k:ℝ) := by
  have pos : 0 < allowance n m (replication n k) p := by
    unfold allowance queryTime Refinement.cost
    positivity
  have ht : 0 < trialLimit n m k p := Nat.mul_pos hk pos
  refine (solve_failure G B box (replication_pos n hk) p _ ht).trans ?_
  refine (add_le_add (risk_le n hk) le_rfl).trans (le_of_eq ?_)
  rw [trialLimit,Nat.cast_mul]
  have : 0 < (allowance n m (replication n k) p : ℝ) := by exact_mod_cast pos
  field_simp
  ring

end
end UniformCut.RAM
