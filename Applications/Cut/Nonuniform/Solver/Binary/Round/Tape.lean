import Applications.Cut.Nonuniform.Solver.Binary.Round.Scores

/-! Compute the number of fair bits and every trial score from the
rational factor, without a supplied entry-size estimate. -/
namespace SC.Solver
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM
open scoped RatTable

variable {α : Type} {e : α ↪ List Bool} {n m : α → ℕ}
  {G : ∀ a, Fin (n a) → Fin (n a) → ℚ} {l : α → List Bool}

theorem tapeLength_polyTime
    (hF : ComputableInPolyTime
      (fun a => RowTable.ofMatrix (Matrix.of (factor (G a)).2)) e RatTable.enc) :
    ComputableInPolyTime (fun a => tapeLength (G a)) e encUnary :=
  (Round.width_polyTime.comp hF).of_enc_eq fun a => congrArg _ (Round.width_eq (G a)).symm

theorem scoreTape_polyTime
    (hF : ComputableInPolyTime
      (fun a => RowTable.ofMatrix (Matrix.of (factor (G a)).2)) e RatTable.enc)
    (hm : ComputableInPolyTime m e encUnary) (hl : ComputableInPolyTime l e encBits) :
    ComputableInPolyTime
      (fun a => RowTable.ofMatrix (Matrix.of fun i =>
        fastSampler (factor (G a)).2
          (unpack (G a) (Tapes.rows (m a) (tapeLength (G a)) (l a) i))))
      e RatTable.enc :=
  (Round.scores_polyTime hF hm hl).of_enc_eq fun a =>
    congrArg _ (Round.scores_eq (G a) (l a) (m a)).symm

/-- A uniform flat tape of sufficient length implements the exact
distribution of the input to the repetition theorem. -/
theorem fromBits_probability {d k : ℕ} (C D G : Fin d → Fin d → ℚ)
    (hc : ∀ x y, 0 ≤ C x y) (hw : ∀ x y, 0 ≤ D x y) (hn : 2 ≤ d) (h : Ready D G)
    {B : ℝ} (hb : (gramCost C G : ℝ) ≤ B) (t : ℕ) (le : 67108864*t*tapeLength G ≤ k) :
    1 - (1/2:ℝ)^t ≤ ((BitString.uniformList k).toOuterMeasure
      {w | achieves C D B (fromBits G C D (Tapes.rows (67108864*t) (tapeLength G) w))}).toReal := by
  have law := Tapes.distribution le fun w => achieves C D B (fromBits G C D w)
  rw [PMF.toOuterMeasure_map_apply] at law
  exact (high_probability C D G hc hw (by simpa using hn) h hb t).trans_eq law.symm

end SC.Solver
