import Algorithms.Laplacian.Execution.Setup.Rates
import Algorithms.Machine.Randomness.Online.Expectation

/-! Common result for the exact law and the bounded driver. The
confidence exponent is δ and the internal per-call hazard is risk. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Online Setup
noncomputable section
variable {n m : ℕ} {G : Graph n m} {δ η ε : ℝ}

structure Job (n : ℕ) where
  src : Online.Source
  rounds : ℕ
  plan : Plan
  code : Flat.Block 24
  ret : Reg
  backup : Reg
  initial : Flat.State 24
  rep : Discrete.Result (n+1) → Flat.Exit 24 → Prop
  valid : Flat.Exit 24 → Prop
  accurate : Flat.Exit 24 → Prop

namespace Job
variable (j : Job n)
def step := machine j.src j.code j.ret
def limit (m : ℕ) (δ η : ℝ) := j.plan.deadline n m (Setup.copies n δ η) (confidence n δ)
def finite (m : ℕ) (δ η : ℝ) :=
  bounded j.src j.code j.ret j.backup j.initial n (j.limit m δ η)
def bad (a : Flat.Exit 24) := failureIndicator (j.accurate a)
def time (m : ℕ) (δ η : ℝ) := j.plan.meanTime n m (Setup.copies n δ η)
def calls (m : ℕ) (δ η : ℝ) := 2*Plan.samples n m (Setup.copies n δ η)*j.src.calls
def peak (m : ℕ) (δ η : ℝ) := j.limit m δ η+j.src.cost+Fallback.time n
end Job

structure ResultBound (G : Graph n m) (δ η : ℝ) (j : Job n) : Prop where
  positive : 0 < η
  exactProgram : Verified G (Setup.pos n δ positive) j.src (confidence n δ) η (Setup.risk n m δ η)
    j.plan j.code j.ret j.backup j.initial j.rep j.valid j.accurate
  rates : Rates n m δ η j.src j.rounds j.plan
  terminates : AlmostSure j.step j.initial
  mean : Expected j.step j.initial (fun _ t _ => t) (j.time m δ η)
  randomness : Expected j.step j.initial (fun _ _ q => (q*j.src.calls:ℕ)) (j.calls m δ η)
  exactFailure : Expected j.step j.initial (fun a _ _ => j.bad a) (1/(n:ℝ)^δ)
  jointFailure : (Online.run j.step (j.limit m δ η) j.initial).expectReal
    (fun a => a.result.elim 1 j.bad) ≤ 1/(n:ℝ)^δ
  always : ∀ a ∈ (j.finite m δ η).support, j.valid a
  boundedFailure : (j.finite m δ η).expectReal j.bad ≤ 1/(n:ℝ)^δ

namespace ResultBound
variable {j : Job n}

theorem of_verified (hn : 1 < n) (hd : 1 < δ) (he : 0 < η) (hm : n ≤ 2*m)
    (v : Verified G (Setup.pos n δ he) j.src (confidence n δ) η (Setup.risk n m δ η)
      j.plan j.code j.ret j.backup j.initial j.rep j.valid j.accurate)
    (cost : Charges j.src n ((m+n)*Setup.copies n δ η) j.rounds j.plan) :
    ResultBound G δ η j := by
  have le := loss_le hn (Setup.pos n δ he) m δ
  refine ⟨he,v,Setup.rates hm hd he v.accuracy.half cost,v.terminates,v.execution.mean_time.expected,
    v.execution.expected_draws,?_,?_,v.always,v.bounded_failure.trans le⟩
  · apply Online.expected (by intros; unfold Job.bad failureIndicator; split <;> simp)
    intro t
    have loss : 0 ≤ Plan.loss n m (Setup.copies n δ η) (confidence n δ) (Setup.risk n m δ η) :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hazard_nn ..)) (by positivity)
    exact (v.exact_failure t).trans ((le_add_of_nonneg_right loss).trans le)
  apply le_trans _ le
  apply le_trans _ (add_le_add (v.exact_failure (j.limit m δ η)) v.timeout)
  unfold Job.limit Job.step
  rw [← Cslib.ProbComp.expectReal_add]
  apply Cslib.ProbComp.expectReal_mono_on_support
  intro z _
  cases e : z.result <;> simp [Job.bad,e,unfinished,observed]

theorem workspace (h : ResultBound G δ η j) :
    Workspace j.src (j.code.program j.ret) j.initial (j.limit m δ η)
        (j.limit m δ η+j.src.cost) ∧
    Flat.Space j.src ((Flat.Block.cpu Fallback.program).program j.backup)
        (0,Fallback.start n) (Fallback.time n) (Fallback.time n) ∧
    (j.peak m δ η:ℝ) ≤ 2400000000*loadFactor j.src j.rounds*δ*leading n m δ η :=
  ⟨Online.workspace ..,Flat.space _ _ _ _,h.rates.peak⟩

theorem queries (h : ResultBound G δ η j) :
    (∀ t, (Meter.record (Online.run j.step t j.initial) 0).expectReal
      (fun z => (z.2:ℝ)) ≤ j.calls m δ η) ∧
    ∀ z ∈ (Meter.record (Online.run j.step (j.limit m δ η) j.initial) 0).support,
      z.2 ≤ j.limit m δ η/(j.src.cost+1)*j.src.calls :=
  ⟨h.exactProgram.execution.mean_queries,
    Online.queries j.src (j.code.program j.ret) j.initial _⟩

end ResultBound
end
end GraphAlgorithms.Elim.Incidence.Machine.Exact
