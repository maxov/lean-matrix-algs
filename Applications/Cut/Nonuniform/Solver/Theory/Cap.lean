import Applications.Cut.Nonuniform.Solver.Theory.Gaussian

/-! Bound every entry of a Gram competitor, including pairs across
disconnected components. Add a small diagonal to cover the compression
loss on pairs with positive demand. -/
noncomputable section
namespace SC.Solver
open Finset Matrix
variable {V : Type} [DecidableEq V] {L a T : ℝ} {Q : V → V → ℝ}

def capped (L a : ℝ) (Q : V → V → ℝ) (x y : V) :=
  gaussian L Q x y + if x = y then a else 0

theorem capped_psd (hp : 0 < L) (ha : 0 ≤ a) (h : (Matrix.of Q).PosSemidef) :
    (Matrix.of (capped L a Q)).PosSemidef := by
  have eq : Matrix.of (capped L a Q) = Matrix.of (gaussian L Q) + a • (1 : Matrix V V ℝ) := by
    ext
    simp [capped,Matrix.one_apply]
  rw [eq]
  exact (gaussian_psd h hp).add (PosSemidef.one.smul ha)

theorem capped_dist (x y : V) : gramMetric (capped L a Q) x y =
    compress L (gramMetric Q x y) + if x = y then 0 else 2*a := by
  rw [← gaussian_dist]
  unfold gramMetric capped
  by_cases h : x = y <;> simp [h] <;> ring

theorem capped_tri (hp : 0 < L) (ha : 0 ≤ a) (h : Valid (gramMetric Q))
    (x y z : V) :
    gramMetric (capped L a Q) x z ≤
      gramMetric (capped L a Q) x y + gramMetric (capped L a Q) y z := by
  simp only [capped_dist]
  have h' := compress_tri hp (h.nonneg x y) (h.nonneg y z) (h.tri x y z)
  split_ifs <;> first | linarith | grind

variable [Fintype V] {C D : V → V → ℝ}

theorem capped_cost (hp : 0 < L) (ha : 0 ≤ a) (hc : ∀ i j, 0 ≤ C i j) :
    cost C (gramMetric (capped L a Q)) ≤ cost C (gramMetric Q) + 2*a*(∑ i, ∑ j, C i j) := by
  unfold cost
  simp only [Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [mul_comm (2*a),←mul_add,capped_dist]
  apply mul_le_mul_of_nonneg_left _ (hc i j)
  exact add_le_add (compress_le hp _) (by split <;> linarith)

theorem capped_demand (hp : 0 < L) (ha : 0 < a) (hT : T^2 ≤ a*L)
    (hw : ∀ i j, 0 ≤ D i j) (lower : ∀ i j, 0 < D i j → 1 ≤ T * D i j)
    (h : Valid (gramMetric Q)) (norm : cost D (gramMetric Q) = 1) :
    1 ≤ cost D (gramMetric (capped L a Q)) := by
  rw [←norm]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases w : 0 < D i j
  · have b : D i j * gramMetric Q i j ≤ 1 := by
      rw [←norm]
      exact (single_le_sum (f := fun k => D i k * gramMetric Q i k)
        (fun k _ => mul_nonneg (hw i k) (h.nonneg i k)) (mem_univ j)).trans
          (single_le_sum (f := fun k => ∑ l, D k l * gramMetric Q k l) (fun k _ =>
            sum_nonneg fun l _ => mul_nonneg (hw k l) (h.nonneg k l)) (mem_univ i))
    have le : gramMetric Q i j ≤ T :=
      le_of_mul_le_mul_left ((b.trans (lower _ _ w)).trans_eq (mul_comm _ _)) w
    have sq : (gramMetric Q i j)^2 / L ≤ a :=
      (div_le_iff₀ hp).mpr ((pow_le_pow_left₀ (h.nonneg i j) le 2).trans hT)
    apply mul_le_mul_of_nonneg_left _ w.le
    rw [capped_dist]
    split
    · subst j
      simp [h.self,compress]
    · linarith only [compress_lower hp (h.nonneg i j),ha,sq]
  · simp [(hw i j).antisymm' (le_of_not_gt w)]

omit [Fintype V] in
theorem capped_abs (hp : 0 < L) (ha : 0 ≤ a) (h : Valid (gramMetric Q)) (i j : V) :
    |capped L a Q i j| ≤ L/2 + a := by
  exact (abs_add_le _ _).trans (add_le_add (gaussian_abs hp (h.nonneg _ _))
    (by split <;> simp [abs_of_nonneg ha,ha]))

end SC.Solver
