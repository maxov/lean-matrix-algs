import Algorithms.Solvers.SDP.Theory.Check

/-! Rational verification of a controlled residual and an objective
comparison. The comparator uses the unshifted pencil. In particular a
slack applied to a candidate never relaxes the dual lower bound. -/
namespace MatrixAlgorithms.SDP.Pencil
open Matrix Ellipsoid
variable {d n : ℕ} (P : Pencil d n) (c : Fin d → ℚ) (R ε δ : ℚ)
    (x : Fin d → ℚ) (t : ℚ) (Y : Block n ℚ)

def checkSlack : Bool :=
  decide (0 ≤ t) && decide (t ≤ δ) && checkPSD (P.eval x + t • 1) &&
    checkPSD Y && decide (c ⬝ᵥ x ≤ P.bound c R Y + ε)

theorem checkSlack_iff :
    P.checkSlack c R ε δ x t Y ↔
      0 ≤ t ∧ t ≤ δ ∧ P.Margin (-(t : ℝ)) (embed x) ∧
      (Y.map (Rat.castHom ℝ)).PosSemidef ∧
      embed c ⬝ᵥ embed x ≤ P.lower (embed c) R (Y.map (Rat.castHom ℝ)) + ε := by
  have h : (P.eval x + t • 1).map (Rat.castHom ℝ) =
      P.value (embed x) - (-(t:ℝ)) • 1 := by
    rw [value_embed,neg_smul,sub_neg_eq_add]
    ext i j
    simp [Matrix.one_apply,apply_ite Rat.cast]
  rw [← embed_dot,← bound_cast,← Rat.cast_add]
  simp only [checkSlack,Bool.and_eq_true,checkPSD_iff,decide_eq_true_eq,h,Margin,Rat.cast_le,
    and_assoc]

variable {P c R ε δ x t Y}

theorem checkSlack_sound (ok : P.checkSlack c R ε δ x t Y) :
    0 ≤ t ∧ t ≤ δ ∧ P.Margin (-(t : ℝ)) (embed x) ∧
      ∀ z, InBox R z → P.Feasible z → embed c ⬝ᵥ embed x ≤ embed c ⬝ᵥ z + ε := by
  obtain ⟨ht,hd,hp,hy,hgap⟩ := (P.checkSlack_iff ..).mp ok
  exact ⟨ht,hd,hp,fun _ hz hf =>
    hgap.trans (add_le_add_left (P.dual_bound _ hy hz hf) _)⟩

theorem bounded_slack_checked (P : Pencil d n) (c : Fin d → ℚ)
    (hr : 0 < R) (he : 0 < ε) (hd : 0 < δ) :
    let a := P.bounded c R ε δ
    if a.t ≤ δ then P.checkSlack c R ε δ a.x a.t a.Y = true else P.reject c R a.Y = true := by
  have ⟨h,_,alt⟩ := P.bounded_spec c hr he hd
  dsimp only
  split
  next ht =>
    refine (P.checkSlack_iff ..).mpr ⟨Rat.cast_nonneg.mp h.slack,ht,?_,h.dual,?_⟩
    · rw [Margin,neg_smul,sub_neg_eq_add]
      exact h.primal
    · apply le_trans _ h.gap
      have pos := Rat.cast_pos (K := ℝ) |>.mpr
        (zero_lt_one.trans_le (penalty_spec c hr.le he hd).1)
      exact le_add_of_nonneg_right (mul_nonneg pos.le h.slack)
  next ht => exact (P.reject_iff ..).mpr ⟨h.dual,alt.resolve_left ht⟩

theorem zero_slack_checked (h : P.Feasible (embed 0)) (he : 0 ≤ ε) (hd : 0 ≤ δ) :
    P.checkSlack c 0 ε δ 0 0 0 = true := by
  rw [checkSlack_iff]
  have emb : embed (0 : Fin d → ℚ) = 0 := by ext; simp [embed]
  rw [emb] at h
  simp [he,hd,margin_zero,h,PosSemidef.zero,lower,radius,emb]

end MatrixAlgorithms.SDP.Pencil
