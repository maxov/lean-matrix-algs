import Algorithms.Solvers.SDP.Theory.Interior

/-! Bounded minimization with a rational primal point and dual certificate.
The residual option needs no regularity hypothesis. The exact option takes
a rational point whose entire pencil dominates a specified positive shift. -/
namespace MatrixAlgorithms.SDP
open Matrix Ellipsoid
variable {d n : ℕ}

structure Answer (d n : ℕ) where
  x : Fin d → ℚ
  t : ℚ
  Y : Block n ℚ

def Answer.read (w : Joint.Point d n ℚ) : Answer d n :=
  ⟨Joint.primal w,w 0,Joint.dual w⟩

def penalty (c : Fin d → ℚ) (R ε δ : ℚ) : ℚ :=
  1 + (2 * (R * ∑ i, |c i|) + ε) / δ

theorem penalty_spec (c : Fin d → ℚ) {R ε δ : ℚ} (hr : 0 ≤ R) (he : 0 < ε) (hd : 0 < δ) :
    1 ≤ penalty c R ε δ ∧
      2 * radius R (embed c) + ε ≤ (penalty c R ε δ : ℝ) * δ := by
  constructor
  · unfold penalty
    apply le_add_of_nonneg_right
    positivity
  · have h : 2 * (R * ∑ i, |c i|) + ε ≤ penalty c R ε δ * δ := by
      rw [penalty,add_mul,div_mul_cancel₀ _ hd.ne']
      linarith
    simpa [radius,embed] using (Rat.cast_le (K:=ℝ)).mpr h

namespace Pencil
variable (P : Pencil d n) (c : Fin d → ℚ) (R S ε δ : ℚ)

def solve : Answer d n :=
  Answer.read ((Joint.search P c R S ε).getD 0)

def bounded : Answer d n :=
  P.solve c R (penalty c R ε δ) ε

def exactPoint (z : Fin d → ℚ) (σ : ℚ) : Fin d → ℚ :=
  let a := P.bounded c R ε σ
  repair a.x z σ a.t

variable {R S ε δ}

theorem solve_spec (hr : 0 < R) (hs : 1 ≤ S) (he : 0 < ε) :
    let a := P.solve c R S ε
    P.Certificate (embed c) R S ε (embed a.x) a.t (a.Y.map (Rat.castHom ℝ)) := by
  obtain ⟨w,hw⟩ := Joint.search_complete (P:=P) (c:=c) hr hs he
  have h := Joint.sound hr.le (System.find_sound hw)
  rw [Joint.dual_embed] at h
  simp only [solve,hw,Option.getD_some,Answer.read]
  exact h

/-- The output compares against every exact feasible competitor. It either
has small matrix slack or gives a strict dual proof of box infeasibility. -/
theorem bounded_spec (hr : 0 < R) (he : 0 < ε) (hd : 0 < δ) :
    let a := P.bounded c R ε δ
    let Y := a.Y.map (Rat.castHom ℝ)
    P.Certificate (embed c) R (penalty c R ε δ) ε (embed a.x) a.t Y ∧
    (∀ y, InBox R y → P.Feasible y →
      embed c ⬝ᵥ embed a.x ≤ embed c ⬝ᵥ y + ε) ∧
    (a.t ≤ δ ∨ radius R (embed c) < P.lower (embed c) R Y) := by
  obtain ⟨hs,hb⟩ := penalty_spec c hr.le he hd
  have h := P.solve_spec c hr hs he
  exact ⟨h,h.objective,(h.alternative hb
    (Rat.cast_pos.mpr (zero_lt_one.trans_le hs))).imp_left Rat.cast_le.mp⟩

theorem exactPoint_spec (hr : 0 < R) (he : 0 < ε) {z : Fin d → ℚ} {σ : ℚ}
    (hz : InBox R (embed z)) (hs : 0 < σ) (strict : P.Margin σ (embed z)) :
    let x := embed (P.exactPoint c R ε z σ)
    let Y := (P.bounded c R ε σ).Y.map (Rat.castHom ℝ)
    InBox R x ∧ P.Feasible x ∧ Y.PosSemidef ∧
      embed c ⬝ᵥ x ≤ P.lower (embed c) R Y + ε ∧
      ∀ y, InBox R y → P.Feasible y → embed c ⬝ᵥ x ≤ embed c ⬝ᵥ y + ε := by
  have h := (P.bounded_spec c hr he hs).1
  have budget := (penalty_spec c hr.le he hs).2
  obtain ⟨box,feas,bound⟩ := Certificate.exact _ z σ _ h hz hs strict
    ((le_add_of_nonneg_right (Rat.cast_nonneg.mpr he.le)).trans budget)
  exact ⟨box,feas,h.dual,bound,fun _ hy fy =>
    bound.trans (add_le_add_left (P.dual_bound _ h.dual hy fy) _)⟩

end Pencil
end MatrixAlgorithms.SDP
