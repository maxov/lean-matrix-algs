import NonuniformCut.BitSupply
import NonuniformCut.ComponentWork
import NonuniformCut.ScoreTrials

/-! Preserve the two cases of the SDP reduction. Both deterministic
calls are separate initialized programs. In the second case the score
generation connecting the bit array to the second input is explicit. -/
namespace SC.Tapes
open Cslib Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

variable {n t w : ℕ} {C D G : Fin n → Fin n → ℚ}

def Checked (C D : Fin n → Fin n → ℚ) (w : ℕ) : Prop :=
  let a : Scores.Component.Request := ⟨n,C,D⟩
  ∃ k, ExecutesSlice w (Scores.Component.program.program 26)
    (.initList (.inl 0) (Scores.Component.encoding.encode a))
    (Rational.vector.encode (List.ofFn (Scores.indicator ((freeCut C D).getD ∅)))) k ∧
    k ≤ Scores.Component.budget n+1

def OnTrials (C D G : Fin n → Fin n → ℚ) (t : ℕ) : Prop :=
  let m := 67108864*t
  ∀ b, (∀ x y, Small (G x y) (2^b)) →
    let k := m*bitBound n b
    let w := WordRAM.logWidth 8 (Scores.size n m + k)
    (source w k).IsQueryBounded k ∧ OracleComp.QueriesSatisfy (· = 1) (source w k) ∧
    (∀ cfg ∈ (source w k).support, ∃ d, cfg = .halted 0 d ∧ RAMLib.Tape.filled (start k) k d ∧
      ∀ i : Fin m, ∀ j : Fin (tapeLength G),
        d.mem (1+(j.val+tapeLength G*i.val)) = (arrays m (tapeLength G) k cfg i j).toNat) ∧
    ∀ F : (Fin m → Fin (tapeLength G) → Bool) → Matrix (Fin m) (Fin n) ℚ,
      (∀ a i, F a i = fastSampler (factor G).2 (unpack G (a i))) →
      1 - (1/2:ℝ)^t ≤
        (((source w k).eval.map (arrays m (tapeLength G) k)).toOuterMeasure
          {a | Scores.Runs C D (F a) w (run C D G a) ∧
            achieves C D (2 * sdpValue (realWeights C) (realWeights D)) (run C D G a)}).toReal

theorem reduction (hc : ∀ x y, 0 ≤ C x y) (hd : ∀ x y, 0 ≤ D x y)
    (hD : ∃ x y, x ≠ y ∧ 0 < D x y)
    (point : freeCut C D = none → SolverPoint C D G)
    (width : WordRAM.logWidth 8 n ≤ w) (t : ℕ) :
    Checked C D w ∧
    match freeCut C D with
    | some S => achieves C D (2 * sdpValue (realWeights C) (realWeights D)) S
    | none => OnTrials C D G t := by
  refine ⟨Scores.Component.execute ⟨n,C,D⟩ width,?_⟩
  cases e : freeCut C D with
  | some S =>
    obtain ⟨hdemand,free⟩ := freeCut_some e
    have nn := sdpValue_nonneg (realWeights_nonneg hc) (realWeights D)
    refine ⟨hdemand,?_⟩
    rw [free,zero_div,Rat.cast_zero]
    positivity
  | none =>
    intro b small k u
    let m := 67108864*t
    have hw : WordRAM.logWidth 8 (Scores.size n m) ≤ u := by
      unfold WordRAM.logWidth
      exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log_mono_right (Nat.le_add_right _ k)))
    have fit : WordRAM.Fits u (1+k) := by
      have h := (MatrixAlgorithms.space_of_width (N := Scores.size n m+k) (w := u) le_rfl).2
      change 1+k < 2^u
      omega
    have le : m*tapeLength G ≤ k :=
      Nat.mul_le_mul_left m (by simpa using tapeLength_le G (point e).1.symm b small)
    obtain ⟨queries,bits,post,law⟩ := supply_arrays le fit
    refine ⟨queries,bits,post,fun F hf => ?_⟩
    rw [law]
    apply (rounding_reduction C D G hc hd hD point t).trans
    refine prob_mono fun a ha => ⟨?_,ha⟩
    rw [run,e]
    exact Scores.repeat_run (factor G).2 (fun i => unpack G (a i)) (F a) (hf a) hw

end SC.Tapes
