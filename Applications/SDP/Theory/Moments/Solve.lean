import Applications.SDP.Theory.Moments.Matrix

/-! Linear optimization over a Boolean moment relaxation. The objective
coordinates use the order of `products s`. Feasible moments need not arise
from a distribution on assignments. They give an upper bound for the
maximum over all assignments after adding the requested tolerance. -/
namespace MatrixAlgorithms.SDP.Moments
open Ellipsoid Matrix
open scoped symmDiff
variable {n : ℕ} (s : Supports n)

/-- The sum of coefficient masses counts the off-diagonal slots once
each, even if several slots refer to the same moment. -/
theorem weight_eq : System.weight (system s) =
    1 + (s.dedup.length : ℚ) * (s.dedup.length - 1 : ℚ) := by
  have slot (i j : Index s) :
      (∑ k, |(entry s i j).2 k|) = 1 - if i = j then (1:ℚ) else 0 := by
    by_cases h : i = j
    · simp [h, Form.const]
    · obtain ⟨k,hk⟩ := entry_off s h
      simp [hk, h, Form.coord, Pi.single_apply, apply_ite abs]
  have row (i : Index s) : (∑ k, ∑ j, |(entry s i j).2 k|) = (s.dedup.length - 1 : ℚ) := by
    rw [Finset.sum_comm]
    simp_rw [slot]
    simp [Finset.sum_sub_distrib, Index]
  simp only [System.weight, system, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, Pencil.weight, mass, block, Form.block, Matrix.of_apply]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [row]
  simp [nsmul_eq_mul,mul_sub]

def solve (c : Values s ℚ) (ε : ℚ) : Option (Values s ℚ) :=
  System.maximize (system s) c (radius s) (1 / System.weight (system s)) ε

theorem solve_spec (c : Values s ℚ) {ε : ℚ} (ep : 0 < ε) :
    ∃ x, solve s c ε = some x ∧ Feasible s (embed x) ∧
      ∀ y, Feasible s y → embed c ⬝ᵥ y ≤ embed c ⬝ᵥ embed x + ε := by
  obtain ⟨z,h,ok,le⟩ := System.maximize_margin (system s) c (radius_pos s) zero_lt_one ep
    (outer s) (by simpa using seed s : System.Margin (system s) ((1:ℚ):ℝ) 0)
  exact ⟨z,h,(feasible_iff s _).mp ok,fun y hy => le y ((feasible_iff s y).mpr hy)⟩

/-- Evaluate a squarefree monomial on a sign assignment. -/
def character (v : Fin n → Bool) (a : Finset (Fin n)) : ℝ :=
  ∏ i ∈ a, if v i then (1:ℝ) else -1

theorem character_mul (v : Fin n → Bool) (a b : Finset (Fin n)) :
    character v (a ∆ b) = character v a * character v b := by
  let f (i : Fin n) : ℝ := if v i then 1 else -1
  have eq : a ∆ b = (a ∪ b) \ (a ∩ b) := by
    ext i
    simp only [Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    tauto
  have sq : (∏ i ∈ a ∩ b, f i) * (∏ i ∈ a ∩ b, f i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by cases h : v i <;> simp [f,h]
  change (∏ i ∈ a ∆ b, f i) = (∏ i ∈ a, f i) * (∏ i ∈ b, f i)
  rw [eq, ← Finset.prod_union_inter, ← Finset.prod_sdiff Finset.inter_subset_union,
    mul_assoc, sq, mul_one]

noncomputable def assignment (v : Fin n → Bool) : Values s ℝ :=
  fun k => character v ((products s).get k)

theorem assignment_feasible (v : Fin n → Bool) : Feasible s (assignment s v) := by
  let a : Index s → ℝ := fun i => character v (s.dedup.get i)
  have eq : matrix s (assignment s v) = vecMulVec a a := by
    ext i j
    rw [vecMulVec_apply]
    change _ = character v (s.dedup.get i) * character v (s.dedup.get j)
    rw [← character_mul]
    by_cases h : i = j
    · simp [h, character]
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp (pair_mem s i j h)
    change Form.val (linear s (pair s i j)) _ = character v (pair s i j)
    rw [← hk,linear_get,Form.val_coord]
    rfl
  rw [Feasible,eq]
  simpa using posSemidef_vecMulVec_self_star a

/-- The returned value plus ε dominates every Boolean assignment. -/
theorem upper_certificate (c : Values s ℚ) {ε : ℚ} (ep : 0 < ε) :
    ∃ x, solve s c ε = some x ∧ Feasible s (embed x) ∧
      ∀ v, embed c ⬝ᵥ assignment s v ≤ embed c ⬝ᵥ embed x + ε := by
  obtain ⟨x,h,hx,le⟩ := solve_spec s c ep
  exact ⟨x,h,hx,fun v => le _ (assignment_feasible s v)⟩

end MatrixAlgorithms.SDP.Moments
