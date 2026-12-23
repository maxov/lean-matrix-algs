import Applications.Cut.Nonuniform.Supply.BatchTrial
import Applications.Cut.Nonuniform.Components.Work

/-! Preserve the two cases of the SDP reduction. Both deterministic
calls are separate initialized programs. Only after a failed component search do we
use a solver point. The rounding program reads the actual generated bits. -/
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
  ∃ h : Ready D G, ∀ b (small : ∀ x y, Small (G x y) (2^b)),
    let k := m*bitBound n b
    let w := WordRAM.logWidth 11 (BatchRAM.extent n b m k)
    Certified C h small m k w (achieves C D (2 * sdpValue (realWeights C) (realWeights D)))
      (1-(1/2:ℝ)^t)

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
    have ready := (point e).1
    refine ⟨ready,?_⟩
    intro b small k u
    have le : (67108864*t)*tapeLength G ≤ k :=
      Nat.mul_le_mul_left _ (by simpa using tapeLength_le G ready.symm b small)
    apply certify ready small le le_rfl
    simpa only [run,e] using rounding_reduction C D G hc hd hD point t

end SC.Tapes
