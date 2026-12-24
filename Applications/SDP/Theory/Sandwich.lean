import Applications.SDP.Theory.Theta

/-! The Lovász sandwich inequalities for the computed matrix.
Each color class in a coloring of the complement is a clique. -/
namespace MatrixAlgorithms.SDP.Theta
open Matrix
variable {n k : ℕ} {A : Block n ℚ}

def CliqueCover (A : Block n ℚ) (color : Fin n → Fin k) :=
  ∀ i j, color i = color j → i ≠ j → edge A i j

private theorem classes (color : Fin n → Fin k) (i j : Fin n) :
    ∑ t, ((if color i = t then (k:ℝ) else 0) - 1) *
      ((if color j = t then (k:ℝ) else 0) - 1) =
      (if color i = color j then (k:ℝ)^2 else 0) - k := by
  simp only [sub_mul, mul_sub,one_mul,mul_one,Finset.sum_sub_distrib]
  simp [ite_mul,sq]

/-- Every coloring of the complement bounds every feasible theta objective. -/
theorem value_le_cover {M : Block n ℝ} (hm : Feasible A M)
    {color : Fin n → Fin k} (hc : CliqueCover A color) : value M ≤ (k:ℝ) := by
  by_cases zero : k = 0
  · subst k
    have hn : n = 0 := by
      by_contra hn
      exact Fin.elim0 (color ⟨0,Nat.pos_of_ne_zero hn⟩)
    subst n
    simp [value]
  have pos : (0:ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero zero)
  let v (t : Fin k) (i : Fin n) := (if color i = t then (k:ℝ) else 0) - 1
  have h : 0 ≤ ∑ t, v t ⬝ᵥ (M *ᵥ v t) :=
    Finset.sum_nonneg fun t _ => hm.1.dotProduct_mulVec_nonneg (v t)
  have eq : (∑ t, v t ⬝ᵥ (M *ᵥ v t)) = (k:ℝ)^2 * M.trace - k * value M := by
    simp only [dotProduct,Matrix.mulVec,Finset.mul_sum,trace,diag_apply,value]
    rw [Finset.sum_comm,←Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm,show (k:ℝ)^2*M i i = ∑ j, if i = j then (k:ℝ)^2*M i j else 0 by simp,
      ←Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [show ∀ t, v t i * (M i j * v t j) = v t i * v t j * M i j by intro; ring]
    rw [←Finset.sum_mul,classes]
    by_cases ij : i = j
    · subst j
      simp [sub_mul]
    by_cases cc : color i = color j
    · simp [ij,hm.2.1 i j (hc i j cc ij)]
    · simp [ij,cc]
  have tr : M.trace ≤ 1 := by rw [hm.2.2]; split <;> norm_num
  rw [eq] at h
  apply le_of_mul_le_mul_left _ pos
  nlinarith only [h,mul_le_mul_of_nonneg_left tr (sq_nonneg (k:ℝ))]

/-- The same output simultaneously bounds all independent sets from above
up to ε and every clique cover from below. -/
theorem sandwich (A : Block n ℚ) {ε : ℚ} (ep : 0 < ε) :
    ∃ Q, solve A ε = some Q ∧ Feasible A (Q.map (Rat.castHom ℝ)) ∧
      (∀ S, Independent A S → (S.card:ℝ) ≤ value (Q.map (Rat.castHom ℝ)) + ε) ∧
      ∀ {k : ℕ} (color : Fin n → Fin k), CliqueCover A color →
        value (Q.map (Rat.castHom ℝ)) ≤ k := by
  obtain ⟨Q,run,good,upper⟩ := upper_certificate A ep
  exact ⟨Q,run,good,upper,fun _ cover => value_le_cover good cover⟩

end MatrixAlgorithms.SDP.Theta
