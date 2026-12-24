import Applications.Cut.Nonuniform.Solver.Theory.System

/-! A diagonal comparator supplies the unit margin for every block.
It suffices to exhibit a single positive off-diagonal demand. -/
namespace SC.Solver
open MatrixAlgorithms.SDP Pattern Matrix Finset
variable {n : ℕ} {D : Fin n → Fin n → ℚ} {T B : ℚ}

theorem seed (hd : ∀ x y, 0 ≤ D x y) (ht : 1 ≤ T) (hb : T+1 ≤ B)
    (hxy : ∃ x y, x ≠ y ∧ 1 ≤ T*D x y) :
    ∃ u, System.Margin (system D B) 1 u := by
  obtain ⟨x,y,ne,hxy⟩ := hxy
  have tp : 1 ≤ (T:ℝ) := by exact_mod_cast ht
  have tn : 0 ≤ (T:ℝ) := zero_le_one.trans tp
  have bp : (T:ℝ)+1 ≤ B := by exact_mod_cast hb
  let M : Block n ℝ := (T:ℝ) • (1 : Block n ℝ)
  have pos : M.PosSemidef := PosSemidef.one.smul tn
  have diff {i j : Fin n} (ne : i ≠ j) : gramMetric M i j = 2*T := by
    simp [M,gramMetric,ne,two_mul]
  refine ⟨flatten M,?_⟩
  rw [system_margin,Pattern.margin,recover B pos]
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · have nn (i j) : 0 ≤ realWeights D i j * gramMetric M i j :=
      mul_nonneg (realWeights_nonneg hd _ _) (metric_nonneg pos _ _)
    have xy : (1:ℝ) ≤ T*realWeights D x y := by
      simpa [realWeights] using Rat.cast_le (K := ℝ) |>.mpr hxy
    calc
      _ ≤ realWeights D x y * gramMetric M x y := by rw [diff ne]; linarith
      _ ≤ ∑ j, realWeights D x j * gramMetric M x j :=
        single_le_sum (fun j _ => nn x j) (mem_univ y)
      _ ≤ cost (realWeights D) (gramMetric M) :=
        single_le_sum (fun i _ => sum_nonneg fun j _ => nn i j) (mem_univ x)
  · unfold M
    rw [←sub_smul]
    exact PosSemidef.one.smul (sub_nonneg.mpr tp)
  · intro k
    change |M _ _|+1 ≤ (B:ℝ)
    simp only [M,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    split <;> simp [abs_of_nonneg tn] <;> linarith
  · intro i j k a b c
    rw [diff a,diff b,diff c]
    linarith

end SC.Solver
