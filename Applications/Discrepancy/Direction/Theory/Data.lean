import Applications.Discrepancy.Gaussian.Theory.Scale
import Applications.Discrepancy.Curvature.Theory.Select

/-!
# Rational input to the tangent selection problem

The two factors of √8 in a compressed moment combine before taking
traces. Rationality follows directly from closure under matrix operations.
-/

namespace MatrixDiscrepancy
open Matrix Binomial

variable {ι δ : Type} [Fintype ι] [Fintype δ] [DecidableEq δ] {p : ℕ}
variable {B : ι → Matrix δ δ ℂ} {A : ∀ i, SpectralCap (B i) p}
variable {D M W : Matrix δ δ ℂ} {X U : ι → Matrix δ δ ℂ} {x r h u : ι → ℝ}

private theorem compressed_rational {a : SpectralCap D p}
    (hQ : a.Q ∈ gaussianRat.matrix) (hM : M ∈ gaussianRat.matrix) :
    (compMat a)ᴴ * M * compMat a ∈ gaussianRat.matrix := by
  unfold compMat
  rw [conjTranspose_smul, star_trivial, a.hermQ.eq, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)]
  simpa only [Rat.cast_ofNat] using rat_smul_mem (8 : ℚ)
    (gaussianRat.matrix.mul_mem (gaussianRat.matrix.mul_mem hQ hM) hQ)

theorem gap_rational {a : SpectralCap D p} {x r : ℝ}
    (hQ : a.Q ∈ gaussianRat.matrix) (hM : M ∈ gaussianRat.matrix)
    (hx : ∃ q : ℚ, (q : ℝ) = x) (hr : ∃ q : ℚ, (q : ℝ) = r) :
    ∃ q : ℚ, (q : ℝ) = gap a x r M := by
  obtain ⟨z,hz⟩ := Scale.trace_rational
    (pow_mem (compressed_rational hQ (gaussian_inverse hM)) p)
  have hz : (z : ℝ) = moment p (compMat a) M := hz.symm
  obtain ⟨s,hs⟩ := hx
  obtain ⟨t,ht⟩ := hr
  exact ⟨t^2 / (4-s^2) - 25*(1+z), by simp [gap, hs, ht, hz]⟩

private theorem momentL_rational (Q : Matrix δ δ ℂ) (p : ℕ)
    (hQ : ∀ {Z : Matrix δ δ ℂ}, Z ∈ gaussianRat.matrix → Qᴴ * Z * Q ∈ gaussianRat.matrix)
    (hM : M ∈ gaussianRat.matrix) (hW : W ∈ gaussianRat.matrix) :
    ∃ q : ℚ, (q : ℝ) = momentL p Q M W := by
  have hi := gaussian_inverse hM
  obtain ⟨q,hq⟩ := Scale.trace_rational (gaussianRat.matrix.mul_mem
    (pow_mem (hQ hi) (p-1))
    (hQ (gaussianRat.matrix.mul_mem (gaussianRat.matrix.mul_mem hi hW) hi)))
  refine ⟨p * q, ?_⟩
  rw [momentL_apply, Matrix.mul_assoc Qᴴ M⁻¹ W, Matrix.mul_assoc Qᴴ (M⁻¹ * W) M⁻¹,
    hq, Rat.cast_mul, Rat.cast_natCast]

theorem cap_momentL_rational {a : SpectralCap D p}
    (hQ : a.Q ∈ gaussianRat.matrix) (hM : M ∈ gaussianRat.matrix)
    (hW : W ∈ gaussianRat.matrix) :
    ∃ q : ℚ, (q : ℝ) = momentL p (compMat a) M W :=
  momentL_rational _ p (fun h => compressed_rational hQ h) hM hW

theorem totL_rational (hQ : ∀ i, (A i).Q ∈ gaussianRat.matrix)
    (hM : M ∈ gaussianRat.matrix) (hx : ∀ i, ∃ q : ℚ, (q : ℝ) = x i)
    (hr : ∀ i, ∃ q : ℚ, (q : ℝ) = r i) (hW : W ∈ gaussianRat.matrix) :
    ∃ q : ℚ, (q : ℝ) = totL p (fun i => compMat (A i)) M
      (fun i => gap (A i) (x i) (r i) M) W := by
  obtain ⟨t,ht⟩ := momentL_rational 1 1 (by intro Z hZ; simpa using hZ) hM hW
  choose g hg using fun i => gap_rational (hQ i) hM (hx i) (hr i)
  choose v hv using fun i => cap_momentL_rational (hQ i) hM hW
  exact ⟨t + ∑ i, 25 / (g i)^2 * v i, by simp [totL_apply, ht, hg, hv]⟩

theorem velMap_rational (hX : ∀ i, X i ∈ gaussianRat.matrix)
    (hU : ∀ i, U i ∈ gaussianRat.matrix)
    (hh : ∀ i, ∃ q : ℚ, (q : ℝ) = h i) (hu : ∀ i, ∃ q : ℚ, (q : ℝ) = u i) :
    velMap X U (h,u) ∈ gaussianRat.matrix := by
  change (∑ i, (h i • X i + u i • U i)) ∈ gaussianRat.matrix
  refine sum_mem fun i _ => ?_
  obtain ⟨s,hs⟩ := hh i
  obtain ⟨t,ht⟩ := hu i
  rw [← hs, ← ht]
  exact gaussianRat.matrix.add_mem (rat_smul_mem s (hX i)) (rat_smul_mem t (hU i))

theorem trialJac_rational (hQ : ∀ i, (A i).Q ∈ gaussianRat.matrix)
    (hM : M ∈ gaussianRat.matrix) (hx : ∀ i, ∃ q : ℚ, (q : ℝ) = x i)
    (hr : ∀ i, ∃ q : ℚ, (q : ℝ) = r i)
    (hX : ∀ i, X i ∈ gaussianRat.matrix) (hU : ∀ i, U i ∈ gaussianRat.matrix)
    (hh : ∀ i, ∃ q : ℚ, (q : ℝ) = h i) (hu : ∀ i, ∃ q : ℚ, (q : ℝ) = u i)
    (i : ι) : ∃ q : ℚ, (q : ℝ) = trialJac X U p (fun i => compMat (A i)) M x r (h,u) i := by
  obtain ⟨v,hv⟩ := cap_momentL_rational (hQ i) hM (velMap_rational hX hU hh hu)
  obtain ⟨a,ha⟩ := hx i
  obtain ⟨b,hb⟩ := hr i
  obtain ⟨s,hs⟩ := hh i
  obtain ⟨t,ht⟩ := hu i
  exact ⟨2*b / (4-a^2) * t + 2*a*b^2 / (4-a^2)^2 * s - 25 * v,
    by simp [trialJac, ha, hb, hs, ht, hv]⟩

/-- Rationality of all three inputs to tangent selection, including the
mixed entries between the two families of matrix slopes. -/
theorem rational_data (hQ : ∀ i, (A i).Q ∈ gaussianRat.matrix)
    (hM : M ∈ gaussianRat.matrix) (hx : ∀ i, ∃ q : ℚ, (q : ℝ) = x i)
    (hr : ∀ i, ∃ q : ℚ, (q : ℝ) = r i)
    (hX : ∀ i, X i ∈ gaussianRat.matrix) (hU : ∀ i, U i ∈ gaussianRat.matrix) :
    let C := fun i => compMat (A i)
    let g := fun i => gap (A i) (x i) (r i) M
    let L := totL p C M g
    (∀ i, ∃ q : ℚ, (q : ℝ) = L (U i)) ∧
    (∀ i j : ι ⊕ ι, ∃ q : ℚ, (q : ℝ) = L (Sum.elim X U i * M⁻¹ * Sum.elim X U j)) ∧
    (∀ h u : ι → ℝ, (∀ i, ∃ q : ℚ, (q : ℝ) = h i) →
      (∀ i, ∃ q : ℚ, (q : ℝ) = u i) → ∀ i, ∃ q : ℚ,
        (q : ℝ) = trialJac X U p C M x r (h,u) i) := by
  have hs : ∀ i : ι ⊕ ι, Sum.elim X U i ∈ gaussianRat.matrix := by
    rintro (i|i)
    · exact hX i
    · exact hU i
  exact ⟨fun i => totL_rational hQ hM hx hr (hU i),
    fun i j => totL_rational hQ hM hx hr
      (gaussianRat.matrix.mul_mem (gaussianRat.matrix.mul_mem (hs i) (gaussian_inverse hM)) (hs j)),
    fun _ _ hh hu => trialJac_rational hQ hM hx hr hX hU hh hu⟩

end MatrixDiscrepancy
