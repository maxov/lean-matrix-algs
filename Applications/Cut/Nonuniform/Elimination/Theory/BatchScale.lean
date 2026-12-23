import Applications.Cut.Nonuniform.Elimination.Theory.BatchHeight
import Applications.Cut.Nonuniform.Radius.Theory.Selection

/-! Scale weights and the compressed grid have logarithmic size
parameters even for a mesh with exponentially many positions. -/
namespace SC
open Finset
variable {b n : ℕ} {d : Fin n → Fin n → ℚ} {r : ℚ}

theorem radius_height (small : ∀ x y, Small (d x y) (2^(4*b+3)))
    (u : Fin (rationalScales d).card) : Small (Radii.atRank d u) (2^(8*b+30)) := by
  obtain ⟨x,y,e⟩ := (rationalScales_greedy d).2.1 _ (orderEmbOfFin_mem _ _ u)
  have h : Small (4096:ℚ) (2^12) := by unfold Small; decide
  change Small ((rationalScales d).orderEmbOfFin rfl u) _
  rw [← e,show 8*b+30 = (4*b+15)+(4*b+15) by omega,pow_add]
  exact small_div ((small x y).mono (Nat.pow_le_pow_right (by decide) (by omega)))
    (h.mono (Nat.pow_le_pow_right (by decide) (by omega))) (by norm_num)

theorem mesh_height (small : ∀ x y, Small (d x y) (2^b))
    (hr : Small r (2^b)) : mesh d r ≤ 2^(2*b+1) := by
  have h : univ.sup (fun p : Fin n × Fin n => ⌈r / d p.1 p.2⌉₊) ≤ 2^b * 2^b :=
    Finset.sup_le (fun _ _ => Nat.ceil_le.mpr (hr.ratio (small _ _)))
  rw [mesh,pow_succ,two_mul,pow_add]
  have : 0 < 2^b * 2^b := by positivity
  omega

theorem index_height (small : ∀ x y, Small (d x y) (2^b))
    (hr : Small r (2^b)) (pos : 0 < r) (x z : Fin n) :
    fastIndex d x r (mesh d r) z ≤ 2^(4*b+1) := by
  have eq : 4*b+1 = (b+b)+(2*b+1) := by omega
  rw [fastIndex,Nat.ceil_le,eq,pow_add,pow_add]
  have h := mesh_height small hr
  have hp := mesh_pos d r
  calc
    _ ≤ d x z / (r / mesh d r) := by gcongr; exact sub_le_self _ pos.le
    _ = (d x z / r) * (mesh d r : ℚ) := by rw [div_div_eq_mul_div,mul_div_right_comm]
    _ ≤ ((2^b*2^b : ℕ):ℚ) * (mesh d r : ℚ) :=
      mul_le_mul_of_nonneg_right ((small x z).ratio hr) (by positivity)
    _ ≤ _ := by exact_mod_cast Nat.mul_le_mul_left (2^b*2^b) h

end SC
