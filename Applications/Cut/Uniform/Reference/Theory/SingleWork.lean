/-
  The singleton controller needs no partition oracle. Its one level of
  tests has a uniform polynomial work budget for every input tape.
-/
import Applications.Cut.Uniform.Reference.Theory.Results
import Applications.Cut.Uniform.Experiment.Theory.MatchTurn

noncomputable section
namespace UniformCut.Work
open RealCut Observed CutCertificate Sides MeasureTheory
variable {V E : Type} {vs : List V} {es : List E} {src dst : E → V}

def singleOwner (_ : Unit) (v : V) := some v

theorem singleLayout (G : Graph vs es src dst) (n : 2 ≤ vs.length) :
    SparseTests.Layout vs vs (singleton vs n) [()] singleOwner := by
  refine ⟨G.ndV, G.allV, by simp, by simp, fun _ => (), ?_⟩
  intro l x i
  cases l
  change some x = some i ↔ () = () ∧ x ∈ [i]
  simp

variable [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] {u : E → ℝ}

set_option maxHeartbeats 800000 in
/-- Measured replay of the reference controller. Setup and each solve
    have separate polynomial cost allowances. The operation bounds are
    deterministic, while the failure bound also covers oversized draws. -/
theorem reference_measured (G : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst) (hu : ∀ e, 0 < u e)
    (density : es.length ≤ vs.length^2) (c setup sdd : ℕ)
    (setup_le : setup ≤ (vs.length + es.length) * vs.length ^ 13)
    (sdd_le : sdd ≤ (vs.length + es.length) * vs.length ^ 13) :
    let K := singletonK vs es
    let r := precision vs.length 13 c
    let N := limit es vs K
    N ≤ 5 * vs.length^39 ∧
    ∃ (t : ℝ) (F : Side ℝ vs) (i : V) (B : Tape.Engine G (E ⊕ V) (Tape.Labels es vs K)),
      Clipping.Certificate vs es src dst u t F ∧
      B.u = Clipping.clip vs es t u ∧ B.K = K ∧
      let start := Tape.initial es vs (singleton vs n) K i
      let frames := fun z => MatchTurn.frames B 13 c (tolerance r) N start
        (Tape.rounded vs (72*r) (Tape.accuracy vs es (tolerance r)) z)
      let answer := fun z => MatchTurn.output (MatchTurn.play B vs [()] singleOwner 13 c sdd
        (MatchTurn.forget start) (frames z))
      (∀ z, let bill := Metered.bill vs es src dst vs [()] singleOwner B.u K 13 c setup sdd (frames z)
            bill.1 ≤ 400 * (3*13+c+4) * vs.length^52 ∧
            bill.2 ≤ 10000 * (3*13+c+4)^2 * (vs.length + es.length) * vs.length^65) ∧
      (tapeLaw (drawLaw V Cauchy.law)).real
        {z | ¬ (∃ Z : Side ℝ vs, answer z = some Z.val ∧
               Accurate vs es src dst u (Clipping.choose vs es src dst u Z F)) ∨
               Huge V N r z} ≤ ((vs.length:ℝ)^c)⁻¹ := by
  obtain ⟨t,F,cert,calls,run⟩ := reference G n conn hu density c
  obtain ⟨i,out,_,_,⟨B,bj,bq,bu,bb,bk,produced⟩,risk⟩ := run
  have lay := singleLayout G n
  have scale := single_scale n
  have lim : limit es vs (singletonK vs es) ≤ 5 * (vs.length ^ 13)^3 := by
    rw [← pow_mul]
    exact calls
  have levels : [()].length ≤ vs.length^13 := (bits_pos _).trans_le scale
  have cost := budget_for G lay 13 c (vs.length^13) n scale lim levels setup sdd setup_le sdd_le
  rw [← pow_mul, ← pow_mul] at cost
  let r := precision vs.length 13 c
  let start := Tape.initial es vs (singleton vs n) (singletonK vs es) i
  let z' := Tape.rounded vs (72*r) (Tape.accuracy vs es (tolerance r))
  have paid (z : ℕ → Draw V) := MatchTurn.horizon B lay density bj bq bb 13 c setup sdd
    (tolerance r) start (z' z)
  refine ⟨calls,t,F,i,B,cert,bu,bk,?_,?_⟩
  · intro z
    have a := (paid z).2
    rw [bk] at a
    exact ⟨a.1.trans cost.1, a.2.trans cost.2⟩
  · refine (measureReal_mono ?_).trans risk
    intro z bad
    rcases bad with bad | huge
    · left
      rintro ⟨Z,hz,acc⟩
      apply bad
      refine ⟨Z,?_,acc⟩
      have same := (paid z).1
      rw [bk] at same
      rw [produced] at hz
      exact same.trans (congrArg (Option.map Subtype.val) hz)
    · exact .inr huge

end UniformCut.Work
