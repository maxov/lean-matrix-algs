import Applications.Cut.Nonuniform.Solver.Binary.Accuracy
import Applications.Cut.Nonuniform.Supply.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

/-! The earlier RAM reduction instantiated with the computed SDP point.
The component check, fair-bit source and rational trial program retain
their separate initial configurations. The binary preparation theorem
charges the point and numeric parameters. It does not convert a Turing
tape into a rational RAM memory or combine the clocks of the machines. -/
namespace SC.Solver.RAM
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM
open scoped RatTable

variable {n : ℕ} (C D : Fin n → Fin n → ℚ) (t : ℕ)

/-- The trial size uses the encoded point length as its height parameter. -/
def extent :=
  BatchRAM.extent n (pointBits C D) (67108864*t) (coinCount C D t)

def trialWidth := WordRAM.logWidth 11 (extent C D t)

/-- Parameters for the two RAM calls and their fair-bit source, in order.
The component call uses the first two fields. The trial parameters are
height, repetitions, bits and width. The final fields give the source
clock and an instruction bound on the trial program for every outcome. -/
def parameters :=
  [WordRAM.logWidth 8 n, Scores.Component.budget n + 1,
    pointBits C D, 67108864*t, coinCount C D t, trialWidth C D t,
    6 * coinCount C D t + 7, 2000 * (extent C D t + 1)^6]

/-- No solver, entry-size estimate, memory budget or word width is supplied.
The early branch returns a zero-capacity cut. Otherwise every tape outcome
halts within the deterministic bound and success has probability ≥ 1−2⁻ᵗ. -/
theorem reduction (hc : ∀ x y, 0 ≤ C x y) (hd : ∀ x y, 0 ≤ D x y)
    (hD : ∃ x y, x ≠ y ∧ 0 < D x y) :
    Tapes.Checked C D (WordRAM.logWidth 8 n) ∧
    match freeCut C D with
    | some S => achieves C D (2 * sdpValue (realWeights C) (realWeights D)) S
    | none => ∃ h : Ready D (point C D),
        Tapes.Certified C h (point_small C D) (67108864*t) (coinCount C D t)
          (trialWidth C D t) (achieves C D (2 * sdpValue (realWeights C) (realWeights D)))
          (1 - (1/2:ℝ)^t) := by
  obtain ⟨check,run⟩ := Tapes.reduction hc hd hD
    (fun _ => point_spec C D hc hd hD) le_rfl t
  refine ⟨check,?_⟩
  cases eq : freeCut C D with
  | some S => rw [eq] at run; exact run
  | none =>
    rw [eq] at run
    obtain ⟨h,all⟩ := run
    exact ⟨h,all (pointBits C D) (point_small C D)⟩

section Complexity
attribute [local irreducible] RatTable.enc encRat
variable {α : Type} {e : α ↪ List Bool} {d t : α → ℕ}
  {C D : ∀ a, Fin (d a) → Fin (d a) → ℚ}

private theorem width_polyTime {u : α → ℕ} (k : ℕ)
    (hu : ComputableInPolyTime u e encUnary) :
    ComputableInPolyTime (fun a => WordRAM.logWidth k (u a)) e encUnary :=
  ComputableInPolyTime.unary_mul' (.const _)
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_log_two.comp hu) (.const 1))

/-- Charge all RAM parameters in unary in addition to the binary Gram
matrix. This also proves polynomial bounds on the numerical clocks. -/
theorem prepare_polyTime
    (hc : ComputableInPolyTime (fun a => Table.table (C a)) e RatTable.enc)
    (hd : ComputableInPolyTime (fun a => Table.table (D a)) e RatTable.enc)
    (ht : ComputableInPolyTime t e encUnary) :
    ComputableInPolyTime
      (fun a => (Table.table (point (C a) (D a)), parameters (C a) (D a) (t a)))
      e (encProd RatTable.enc (encList encUnary)) := by
  have hn : ComputableInPolyTime d e encUnary := by
    change ComputableInPolyTime (fun a => (Table.table (C a)).numRows) e encUnary
    polytime
  have hb := pointBits_polyTime hc hd
  have hk := coinCount_polyTime hc hd ht
  have he : ComputableInPolyTime (fun a => extent (C a) (D a) (t a)) e encUnary := by
    polytime [extent,BatchRAM.extent,GramRAM.limit,BatchRAM.height,minorBits]
  have hw := width_polyTime 8 hn
  have hw' := width_polyTime 11 he
  refine (point_polyTime hc hd).prod ?_
  simp only [parameters,trialWidth,Scores.Component.time]
  polytime

end Complexity
end SC.Solver.RAM
