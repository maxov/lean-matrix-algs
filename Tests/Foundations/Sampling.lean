module
import Computation.Random.Sampling.Law

namespace RAMLib.Sampler
open Cslib Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open scoped ENNReal

example : answer ⟨1,0,[],by decide⟩ = none ∧ price 1 0 []+1 = 18 := by decide
example : answer ⟨1,1,[],by decide⟩ = some 0 ∧ price 1 1 []+1 = 27 := by decide

example (b : ℕ) : 1 - (↑(2^b : ℕ) : ℝ≥0∞) / 2^width (2^b) = 0 := by
  simp [width,Nat.clog_pow _ _ (by decide : 1 < 2),ENNReal.div_self]

/-- Draw 3 (reject), then 1 (accept). -/
private theorem reject_then_accept : ExecutesSlice (M := real) 24 (program.program 10)
    (.initList (.inl 0) (enc.encode ⟨3,2,[true,true,false,true],by decide⟩))
    (output.encode (some 1)) 72 := by
  let x : Input := ⟨3,2,[true,true,false,true],by decide⟩
  have h := executes (w := 24) (x := x) (by unfold x; decide)
  rw [show price x.n x.k x.tape+1 = 72 by unfold x; decide,
    show answer x = some 1 by unfold x; decide] at h
  exact h

example : price 3 2 [true,false,true,true]+1 = 49 ∧
    used 3 2 [true,false,true,true] * width 3 = 2 := by decide

private theorem exhausted : ExecutesSlice (M := real) 24 (program.program 10)
    (.initList (.inl 0) (enc.encode ⟨3,2,[true,true,true,true],by decide⟩))
    (output.encode none) 72 := by
  let x : Input := ⟨3,2,[true,true,true,true],by decide⟩
  have h := executes (w := 24) (x := x) (by unfold x; decide)
  rw [show price x.n x.k x.tape+1 = 72 by unfold x; decide,
    show answer x = none by unfold x; decide] at h
  exact h

private theorem two_attempts :
    let μ := (BitString.sampleList 4).eval.map (result 3 2)
    (μ none).toReal = 1/16 ∧ ∀ i, (μ (some i)).toReal = 5/16 := by
  intro μ
  have h := BitString.eval_sampleList 4
  have e : 2 * width 3 ≤ 4 := by decide
  have third : (3 : ℝ≥0∞) / 2^width 3 ≤ 1 := by
    rw [show width 3 = 2 by decide]
    exact (ENNReal.div_le_iff (by norm_num) (by simp)).mpr (by norm_num)
  have bad : (μ none).toReal = 1/16 := by
    unfold μ
    rw [failure h e, ENNReal.toReal_pow, ENNReal.toReal_sub_of_le (by simpa using third)
      ENNReal.one_ne_top,ENNReal.toReal_div,ENNReal.toReal_pow]
    norm_num [show width 3 = 2 by decide]
  refine ⟨bad,fun i => ?_⟩
  unfold μ at *
  rw [successful h e, ENNReal.toReal_div, ENNReal.toReal_sub_of_le
    (PMF.coe_le_one _ _) ENNReal.one_ne_top,bad]
  norm_num

end RAMLib.Sampler
