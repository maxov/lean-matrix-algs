import Algorithms.Solvers.SDP.Theory.Margin
import Mathlib.Data.Nat.Size

/-! Feasibility from a known bound and a margin, without knowing the
interior point. Both the tolerance and the bound are binary rationals. -/
namespace MatrixAlgorithms.SDP
open Matrix Ellipsoid
variable {d : ℕ}

def scaleBits (R ρ : ℚ) : ℕ := (R / ρ).num.natAbs.size

theorem scaleBits_spec (R ρ : ℚ) (hp : 0 < ρ) :
    (R:ℝ) ≤ 2 ^ scaleBits R ρ * (ρ:ℝ) := by
  rw [← div_le_iff₀ (Rat.cast_pos.mpr hp),← Rat.cast_div]
  let q := R / ρ
  have hn : (q:ℝ) ≤ (q.num.natAbs : ℝ) := by
    have eq : (q:ℝ) = (q.num:ℝ) / q.den := by
      exact_mod_cast q.num_div_den.symm
    have one : (1:ℝ) ≤ q.den := by exact_mod_cast q.den_pos
    rw [eq,Nat.cast_natAbs,Int.cast_abs]
    exact (le_abs_self _).trans (by
      rw [abs_div,abs_of_pos (zero_lt_one.trans_le one)]
      exact div_le_self (abs_nonneg _) one)
  exact hn.trans (by exact_mod_cast (Nat.lt_size_self q.num.natAbs).le)

namespace System
variable {B r : ℚ} {L : System d}

def outer (d : ℕ) (B ρ : ℚ) : ℚ := (d+1 : ℚ) * (B+ρ)

def find (L : System d) (B r : ℚ) : Option (Fin d → ℚ) :=
  let ρ := r / weight L
  let R := outer d B ρ
  solve (oracle L) R (iterations d (scaleBits R ρ) + 1)

theorem find_sound {c : Fin d → ℚ} (h : find L B r = some c) :
    Feasible L (embed c) := (accepted L c).mp (solve_sound h)

private theorem fit {x z : Fin d → ℝ} {ρ : ℚ} (hp : 0 < ρ) (hz : InBox B z)
    (diff : (x-z) ⬝ᵥ (x-z) ≤ (ρ:ℝ)^2) : x ⬝ᵥ x ≤ (outer d B ρ : ℝ)^2 := by
  have hx (i : Fin d) : |x i| ≤ (B:ℝ)+ρ := by
    have ai := abs_le_of_sq_le_sq ((coord_square (x-z) i).trans diff) (Rat.cast_nonneg.mpr hp.le)
    simpa using (abs_add_le (z i) (x i - z i)).trans (add_le_add (hz i) ai)
  calc
    _ ≤ ∑ _ : Fin d, ((B:ℝ)+ρ)^2 := Finset.sum_le_sum fun i _ => by
      rw [← sq,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,outer]
      push_cast
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) d]) (sq_nonneg _)

theorem find_complete {z : Fin d → ℝ} (hb : 0 ≤ B) (hr : 0 < r) (hz : InBox B z)
    (h : Margin L r z) : ∃ c, find L B r = some c := by
  by_cases hd : d = 0
  · subst d
    have acc : oracle L 0 = none := by
      rw [accepted,Subsingleton.elim (embed 0) z]
      exact h.ball (Rat.cast_pos.mpr hr) (x := z) (by simp [sq_nonneg])
    refine ⟨0,?_⟩
    simp only [find,solve,run,initial,acc]
  let ρ := r / weight L
  have hp : 0 < ρ := div_pos hr (weight_pos L)
  have ho : 0 < outer d B ρ := by unfold outer; positivity
  cases eq : find L B r with
  | some c => exact ⟨c,rfl⟩
  | none =>
    exact False.elim (solve_no_ball (Nat.pos_of_ne_zero hd) ho (Rat.cast_pos.mpr hp)
      (scaleBits_spec _ _ hp) (separates L) (Nat.le_succ _) eq
      ⟨z,fun x hx => ⟨h.ball (Rat.cast_pos.mpr hr) (by simpa [ρ] using hx),fit hp hz hx⟩⟩)

end System
end MatrixAlgorithms.SDP
