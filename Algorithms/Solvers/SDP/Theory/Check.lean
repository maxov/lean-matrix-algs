import Algorithms.Solvers.SDP.Theory.Solve

/-! Standalone rational certificate checks. The statements quantify over
arbitrary proposed witnesses, including ones produced by other solvers. -/
namespace MatrixAlgorithms.SDP
open Matrix Ellipsoid
variable {d n : ℕ}

def checkPSD (Y : Block n ℚ) : Bool := decide (Yᵀ = Y) && (PSD.separate Y).isNone

@[simp] theorem checkPSD_iff (Y : Block n ℚ) :
    checkPSD Y = true ↔ (Y.map (Rat.castHom ℝ)).PosSemidef := by
  simp only [checkPSD,Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none]
  constructor
  · exact fun ⟨h,k⟩ => (PSD.separate_eq_none h).mp k
  · intro h
    have sym : Yᵀ = Y := by
      ext i j
      have s := h.isHermitian.apply i j
      simpa [transpose_apply] using s
    exact ⟨sym,(PSD.separate_eq_none sym).mpr h⟩

def rangeBound (R : ℚ) (c : Fin d → ℚ) := R * ∑ i, |c i|

@[simp] theorem rangeBound_cast (R : ℚ) (c : Fin d → ℚ) :
    (rangeBound R c : ℝ) = radius R (embed c) := by
  simp [rangeBound,radius,embed]

namespace Pencil
variable (P : Pencil d n) (c : Fin d → ℚ) (R ε : ℚ) (x : Fin d → ℚ) (Y : Block n ℚ)

def bound := -(Y * P.base).trace - rangeBound R (fun i => c i - (Y * P.coeff i).trace)

def reject := checkPSD Y && decide (rangeBound R c < P.bound c R Y)

def checkGap := checkPSD Y && checkPSD (P.eval x) &&
  decide (∀ i, |x i| ≤ R) && decide (c ⬝ᵥ x ≤ P.bound c R Y + ε)

theorem bound_cast :
    (P.bound c R Y : ℝ) = P.lower (embed c) R (Y.map (Rat.castHom ℝ)) := by
  simp [bound,lower,rangeBound,radius,residual,trace,Matrix.mul_apply,embed]

theorem reject_iff : P.reject c R Y ↔ (Y.map (Rat.castHom ℝ)).PosSemidef ∧
    radius R (embed c) < P.lower (embed c) R (Y.map (Rat.castHom ℝ)) := by
  rw [← bound_cast,← rangeBound_cast]
  simp only [reject,Bool.and_eq_true,checkPSD_iff,decide_eq_true_eq,Rat.cast_lt]

theorem checkGap_iff : P.checkGap c R ε x Y ↔
    (Y.map (Rat.castHom ℝ)).PosSemidef ∧ P.Feasible (embed x) ∧
    InBox R (embed x) ∧ embed c ⬝ᵥ embed x ≤ P.lower (embed c) R (Y.map (Rat.castHom ℝ)) + ε := by
  rw [← embed_dot,← bound_cast,← Rat.cast_add]
  simp only [checkGap,Feasible,value_embed,InBox,embed,and_assoc,Bool.and_eq_true,
    checkPSD_iff,decide_eq_true_eq,← Rat.cast_abs,Rat.cast_le]

variable {P c R ε x Y}

theorem reject_sound (ok : P.reject c R Y) :
    ∀ z, InBox R z → ¬P.Feasible z := by
  obtain ⟨pos,b⟩ := (P.reject_iff ..).mp ok
  exact P.infeasible _ pos b

theorem checkGap_sound (ok : P.checkGap c R ε x Y) :
    InBox R (embed x) ∧ P.Feasible (embed x) ∧
      ∀ z, InBox R z → P.Feasible z → embed c ⬝ᵥ embed x ≤ embed c ⬝ᵥ z + ε := by
  obtain ⟨pos,hf,hx,b⟩ := (P.checkGap_iff ..).mp ok
  exact ⟨hx,hf,fun _ hz fz => b.trans (add_le_add_left (P.dual_bound _ pos hz fz) _)⟩

theorem bounded_checked (P : Pencil d n) (c : Fin d → ℚ) {δ : ℚ}
    (hr : 0 < R) (he : 0 < ε) (hd : 0 < δ) :
    let a := P.bounded c R ε δ
    a.t ≤ δ ∨ P.reject c R a.Y := by
  obtain ⟨h,_,alt⟩ := P.bounded_spec c hr he hd
  exact alt.imp_right fun bad => (P.reject_iff ..).mpr ⟨h.dual,bad⟩

theorem exactPoint_checked (P : Pencil d n) (c : Fin d → ℚ) {z : Fin d → ℚ} {σ : ℚ}
    (hr : 0 < R) (he : 0 < ε) (hz : InBox R (embed z)) (hs : 0 < σ)
    (strict : P.Margin σ (embed z)) :
    P.checkGap c R ε (P.exactPoint c R ε z σ) (P.bounded c R ε σ).Y := by
  obtain ⟨box,feas,y,gap,_⟩ := P.exactPoint_spec c hr he hz hs strict
  exact (P.checkGap_iff ..).mpr ⟨y,feas,box,gap⟩

end Pencil
end MatrixAlgorithms.SDP
