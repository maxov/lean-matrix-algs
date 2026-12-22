module

public import Algorithms.Machine.Randomness.Sampling.Work
public import Algorithms.Machine.Randomness.Sampling.Tape
public import CslibFrontier.Languages.Probabilistic.ExpectReal
import Mathlib.Tactic.Ring

/-! The success, failure and cost laws refer to the same tape as the
assembled execution. Reading a bit and generating a fair supply have
separate charges. -/

@[expose] public section

namespace RAMLib.Tape
open Cslib Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open scoped ENNReal

theorem prefix_mass {m : ProbComp (List Bool)} {n : ℕ} (fair : m.eval = BitString.uniformList n)
    (l : List Bool) (fit : l.length ≤ n) :
    m.eval.map (List.take l.length) l = ((2 : ℝ≥0∞)^l.length)⁻¹ := by
  rw [fair,BitString.uniformList_take fit,BitString.uniformList_apply,ite_eq_left rfl]

/-- The supplier's output words are already the input representation of
a Boolean list. The only embedding is the word tag. -/
theorem source {n w : ℕ} {x : WordRAM.Data 7} (zero : x.regs 0 = 0) (len : x.mem 0 = n)
    (fit : WordRAM.Fits w (1+n)) :
    let run := WordRAM.runRand w (generate.program 0) (6*n+7) (.running ⟨0,x⟩)
    (observe n <$> run).eval = BitString.uniformList n ∧
    ∀ cfg ∈ run.support, ∃ y, cfg = .halted 0 y ∧
      OutputsSlice (fun a => Sum.inl (β := ℝ) (y.mem a)) 0
        ((encList encBool : ValueEncoding real (List Bool)).encode (observe n cfg)) := by
  intro run
  obtain ⟨-,-,post,law⟩ := supply zero len fit
  refine ⟨by rw [ProbComp.eval_map]; exact law,?_⟩
  intro cfg hc
  obtain ⟨y,rfl,_,header,cells,-⟩ := post cfg hc
  refine ⟨y,rfl,?_⟩
  have encB : (encBool (K := ℝ) (less := fun a b => some (decide (a < b)))).encode =
      (fun b => [.inl b.toNat]) := funext encBool_encode
  simp only [observe,bits,encList_encode,encB,← List.map_eq_flatMap,outputsSlice_cons,
    List.length_ofFn,header,len,true_and]
  intro i hi
  have il : i < n := by simpa using hi
  simpa using cells ⟨i,il⟩

end RAMLib.Tape

namespace RAMLib.Sampler
noncomputable section
open Cslib Cslib.Probability Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open scoped ENNReal

variable {n k len w : ℕ} {m : ProbComp (List Bool)}

/-- Every possible tape yields an actual halted execution, including the
outcomes counted as failures. Padding does not change the output law. -/
theorem realization (fair : m.eval = BitString.uniformList len) (enough : k * width n ≤ len)
    (hw : WordRAM.logWidth 6 (n+k+len+1) ≤ w) :
    (∀ l ∈ m.support, ∃ h : k * width n ≤ l.length,
      ExecutesSlice (M := real) w (program.program 10)
        (.initList (.inl 0) (enc.encode ⟨n,k,l,h⟩))
        (output.encode ((result n k l).map Fin.val)) (price n k l+1)) ∧
    m.eval.map (result n k) = (ProbComp.sampleBlockTrials (uniformFinRejectionSpec n) k).eval := by
  constructor
  · intro l hl
    rw [← ProbComp.support_eval,fair,BitString.mem_support_uniformList_iff] at hl
    subst len
    exact ⟨enough,executes (x := ⟨n,k,l,enough⟩) hw⟩
  · rw [ProbComp.eval_sampleBlockTrials]
    exact Tape.law (uniformFinRejectionSpec n) fair enough

theorem failure (fair : m.eval = BitString.uniformList len) (enough : k * width n ≤ len) :
    m.eval.map (result n k) none = (1 - (n : ℝ≥0∞) / 2^width n)^k := by
  have h := acceptProb_uniformFinRejectionSpec n
  rw [Nat.cast_pow,Nat.cast_ofNat] at h
  unfold result
  rw [Tape.law (uniformFinRejectionSpec n) fair (k := k) enough,BlockRejectionSpec.runTrials_none]
  unfold width
  rw [← h,BlockRejectionSpec.acceptProb,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top (BlockRejectionSpec.rejectProb_le_one _)]

/-- Signed payoff plus arbitrary linear charges for reads and instructions.
The first term uses Frontier's output PMF. The second and third terms use
the same path, without independence assumptions. -/
theorem payoff (fair : m.eval = BitString.uniformList len) (enough : k * width n ≤ len)
    (f : Option (Fin n) → ℝ) (bits steps : ℝ) :
    let s := uniformFinRejectionSpec n
    let attempts := (∑ i ∈ Finset.range k, s.rejectProb^i).toReal
    m.expectReal (fun l => f (result n k l) + bits * ↑(used n k l * width n) +
      steps * ↑(price n k l+1)) =
      (∑ o, (s.runTrials k o).toReal * f o) + bits * (attempts * width n) +
      steps * (4*(width n : ℝ) + attempts * (7*(width n : ℝ)+9)+18) := by
  intro s attempts
  have law : m.expectReal (fun l => f (result n k l)) = ∑ o, (s.runTrials k o).toReal * f o := by
    rw [← ProbComp.expectReal_map m (result n k) f,ProbComp.expectReal_eq_tsum,
      ProbComp.eval_map,tsum_fintype]
    exact congrArg (fun μ : PMF (Option (Fin n)) => ∑ o, (μ o).toReal * f o)
      (Tape.law s fair enough)
  have avg : m.expectReal (fun l => (used n k l : ℝ)) = attempts := by
    have h := m.expectReal_toReal (fun l => (used n k l : ℝ≥0∞)) (by simp)
    simp only [ENNReal.toReal_natCast] at h
    rw [h]
    exact congrArg ENNReal.toReal (Tape.mean_blocks s fair enough)
  simp only [price,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    mul_comm (used n k _ : ℝ),ProbComp.expectReal_add,ProbComp.expectReal_mul_left,
    ProbComp.expectReal_const,law,avg]
  ring

variable [NeZero n]

theorem failure_bound (fair : m.eval = BitString.uniformList len) (enough : k * width n ≤ len) :
    m.eval.map (result n k) none ≤ (1/2 : ℝ≥0∞)^k := by
  unfold result
  rw [Tape.law (uniformFinRejectionSpec n) fair (k := k) enough]
  exact runTrials_uniformFinRejectionSpec_none_le n k

theorem successful (fair : m.eval = BitString.uniformList len) (enough : k * width n ≤ len)
    (i : Fin n) :
    m.eval.map (result n k) (some i) = (1 - m.eval.map (result n k) none) / n := by
  unfold result
  rw [Tape.law (uniformFinRejectionSpec n) fair (k := k) enough,
    BlockRejectionSpec.runTrials_some_of_singleLaw (singleLaw_uniformFinRejectionSpec_some n),
    BlockRejectionSpec.runTrials_none,PMF.uniformOfFintype_apply,Fintype.card_fin,div_eq_mul_inv]

theorem conditional (fair : m.eval = BitString.uniformList len) (enough : k * width n ≤ len)
    (i : Fin n) (pos : 0 < 1 - m.eval.map (result n k) none) :
    m.eval.map (result n k) (some i) / (1 - m.eval.map (result n k) none) = 1 / n := by
  rw [successful fair enough,div_eq_mul_inv, div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel pos.ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self),div_eq_mul_inv]

theorem mean (fair : m.eval = BitString.uniformList len) (enough : k * width n ≤ len) :
    m.expect (fun l => (used n k l : ℝ≥0∞)) ≤ 2 := by
  apply Tape.mean_le_two (uniformFinRejectionSpec n) fair enough
  simpa only [BlockRejectionSpec.runTrials_none,pow_one] using
    runTrials_uniformFinRejectionSpec_none_le n 1

theorem expected_bits (fair : m.eval = BitString.uniformList len) (enough : k * width n ≤ len) :
    m.expect (fun l => ↑(used n k l * width n)) ≤ 2 * (width n : ℝ≥0∞) := by
  simp only [Nat.cast_mul,ProbComp.expect_mul_right]
  exact mul_le_mul_left (mean fair enough) _

theorem expected_time (fair : m.eval = BitString.uniformList len) (enough : k * width n ≤ len) :
    m.expect (fun l => ↑(price n k l+1)) ≤ 36 + 18 * (width n : ℝ≥0∞) := by
  simp only [price,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    ProbComp.expect_add_const,ProbComp.expect_const_add,ProbComp.expect_mul_right]
  calc
    _ ≤ 4*(width n : ℝ≥0∞) + 2*(7*(width n : ℝ≥0∞)+9)+17+1 := by
      have := mean fair enough
      gcongr
    _ = _ := by ring

end
end RAMLib.Sampler
