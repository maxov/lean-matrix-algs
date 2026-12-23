/-
  From conditional expected work and accuracy to a deterministic work cap
  and a tail probability for an adaptive sequence of solver requests.
-/
import Applications.Cut.Uniform.Complexity.Theory.ScheduleCost
import Applications.Cut.Uniform.Solver.Theory.VerifySolve
import Applications.Cut.Uniform.Experiment.Theory.Risk

noncomputable section
namespace UniformCut.Retry
open MeasureTheory Work
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Each slot can be unused. Work is for the untruncated trial. Acceptability
    may be correlated with work. For an SDD call it is a residual check. -/
structure Trials (Ω : Type) where
  issued : ℕ → Set Ω
  time : ℕ → ℕ → Ω → ℕ
  valid : ℕ → ℕ → Ω → Prop

namespace Trials
variable (A : Trials Ω) (F : ℕ)

def rejected (i j : ℕ) : Set Ω := {ω | 4*F < A.time i j ω ∨ ¬ A.valid i j ω}

def reach (i : ℕ) : ℕ → Set Ω
  | 0 => A.issued i
  | j+1 => A.rejected F i j ∩ reach i j

def exhausted (Q k : ℕ) := ⋃ i ∈ Finset.range Q, A.reach F i k

omit [MeasurableSpace Ω] in
theorem accepted {Q k : ℕ} {ω : Ω} (h : ω ∉ A.exhausted F Q k)
    (i : ℕ) (hi : i < Q) (used : ω ∈ A.issued i) :
    ∃ j < k, A.time i j ω ≤ 4*F ∧ A.valid i j ω := by
  have no : ω ∉ A.reach F i k := fun bad =>
    h (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hi,bad⟩⟩)
  clear h
  induction k with
  | zero => exact (no used).elim
  | succ j ih =>
    by_cases last : ω ∈ A.rejected F i j
    · obtain ⟨a,b,c⟩ := ih (fun x => no ⟨last,x⟩)
      exact ⟨a,by omega,c⟩
    · have ok := not_or.mp last
      exact ⟨j,by omega,le_of_not_gt ok.1,not_not.mp ok.2⟩

/-- Bounds are required only on the event that the trial is actually
    reached. This is meaningful even if that event has probability zero. -/
def Guarantees (μ : Measure Ω) (Q k : ℕ) : Prop :=
  ∀ i, i < Q → ∀ j, j < k →
    let S := A.reach F i j
    let ν := μ.restrict S
    MeasurableSet S ∧ Integrable (fun ω => (A.time i j ω : ℝ)) ν ∧
    (∫ ω, (A.time i j ω : ℝ) ∂ν) ≤ F * ν.real Set.univ ∧
    ν.real {ω | ¬ A.valid i j ω} ≤ ν.real Set.univ / 4

theorem half {Q k : ℕ} (pos : 0 < F) (g : A.Guarantees F μ Q k)
    (i : ℕ) (hi : i < Q) (j : ℕ) (hj : j < k) :
    μ.real (A.reach F i (j+1)) ≤ μ.real (A.reach F i j) / 2 := by
  obtain ⟨meas,fin,avg,bad⟩ := g i hi j hj
  have p : (0:ℝ) < F := by exact_mod_cast pos
  have b := SDD.capped_trial (μ:=μ.restrict (A.reach F i j))
    (fun ω => (A.time i j ω : ℝ)) (A.valid i j) p (fun _ => by positivity) fin avg bad
  rw [measureReal_restrict_apply' meas,measureReal_restrict_apply_univ] at b
  have eq : {ω | 4*(F:ℝ) < A.time i j ω ∨ ¬ A.valid i j ω} = A.rejected F i j := by
    ext ω
    simp only [rejected,Set.mem_ofPred_eq]
    norm_cast
  rw [eq] at b
  exact b

theorem tail {Q k : ℕ} (pos : 0 < F) (g : A.Guarantees F μ Q k) :
    μ.real (A.exhausted F Q k) ≤ Q / (2:ℝ)^k := by
  have per (i : ℕ) (hi : i < Q) (j : ℕ) (hj : j ≤ k) :
      μ.real (A.reach F i j) ≤ 1 / (2:ℝ)^j := by
    induction j with
    | zero =>
      simp
    | succ j ih =>
      refine (A.half F pos g i hi j hj).trans ?_
      rw [pow_succ,← div_div]
      exact div_le_div_of_nonneg_right (ih (by omega)) (by norm_num)
  simpa only [div_eq_mul_inv, one_mul] using!
    Observed.union_le (μ := μ) Q (fun i => A.reach F i k) (1 / (2:ℝ)^k)
      (fun i hi => per i (Finset.mem_range.mp hi) k le_rfl)

end Trials

/-- Solve count from Work.measured, with target exponent a. -/
def slots (n d a : ℕ) := 400 * (3*d+a+4) * (bits n ^ d)^4

def attempts (n d a : ℕ) := bits (400 * (3*d+a+4)) + bits n * (d*4 + a)

theorem room (n d a : ℕ) : slots n d a * n^a ≤ 2^attempts n d a := by
  let H := 400 * (3*d+a+4)
  let b := bits n
  calc
    _ ≤ 2^bits H * ((2^b)^d)^4 * (2^b)^a := Nat.mul_le_mul
      (Nat.mul_le_mul (width H).le
        (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=b)).le d) 4))
      (Nat.pow_le_pow_left (width n).le a)
    _ = 2^attempts n d a := by
      change _ = 2^(bits H + b * (d*4 + a))
      rw [pow_add,pow_mul,pow_add,pow_mul,mul_assoc]

theorem budget (A : Trials Ω) {F n d a : ℕ} (pos : 0 < F) (hn : 2 ≤ n)
    (g : A.Guarantees F μ (slots n d a) (attempts n d a)) :
    μ.real (A.exhausted F (slots n d a) (attempts n d a)) ≤ ((n:ℝ)^a)⁻¹ := by
  have p : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine (A.tail F pos g).trans ?_
  rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast room n d a

/-- The three kinds of failure may be dependent. For a cut algorithm
    and family construction with failure at most n^(-c-2) each, adding
    all exhausted solve slots still leaves total failure at most n^(-c). -/
theorem joint (A : Trials Ω) {F n d c : ℕ} (pos : 0 < F) (hn : 2 ≤ n)
    (g : A.Guarantees F μ (slots n d (c+2)) (attempts n d (c+2)))
    (cuts setup : Set Ω) (hc : μ.real cuts ≤ ((n:ℝ)^(c+2))⁻¹)
    (hs : μ.real setup ≤ ((n:ℝ)^(c+2))⁻¹) :
    μ.real ((cuts ∪ setup) ∪ A.exhausted F (slots n d (c+2)) (attempts n d (c+2))) ≤
      ((n:ℝ)^c)⁻¹ := by
  have first := (measureReal_union_le _ _).trans (add_le_add hc hs)
  refine ((measureReal_union_le _ _).trans (add_le_add first (budget A pos hn g))).trans ?_
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have p : (0:ℝ) < n := by linarith
  rw [pow_add]
  field_simp
  nlinarith

/-- Deterministic overhead, charging the full clock and verification even
    on the last failed attempt and even in unused slots. -/
theorem overhead {F verify n m d a : ℕ} (size : n ≤ 2*m)
    (time : F ≤ (n+m)*bits n^d) (check : verify ≤ (n+m)*bits n^d) :
    slots n d a * attempts n d a * (4*F + verify) ≤
      6000 * (3*d+a+4) * m * (bits n ^ d)^5 * attempts n d a := by
  have v : (n+m)*bits n^d ≤ 3*m*bits n^d := Nat.mul_le_mul_right _ (by omega)
  calc
    _ ≤ slots n d a * attempts n d a * (5*(3*m*bits n^d)) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = _ := by unfold slots; ring

end UniformCut.Retry
