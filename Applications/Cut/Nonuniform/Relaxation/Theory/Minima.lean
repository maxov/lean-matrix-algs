import Applications.Cut.Nonuniform.Rounding.Theory.Sweep

/-!
The negative-type relaxation and its infimum. A positive-demand cut gives
a feasible one-dimensional embedding. For the reverse estimate, minimize
over the finite family of cuts first. Its minimum divided by the rounding
factor is a lower bound on every feasible objective, hence on the infimum.
-/

noncomputable section
open Finset
namespace SC

variable {V : Type} [Fintype V]

/-- A demand-normalized semimetric realized by squared Euclidean distances. -/
def Feasible (D d : V → V → ℝ) : Prop :=
  Valid d ∧ cost D d = 1 ∧
    ∃ (n : ℕ) (v : V → Fin n → ℝ), ∀ x y, energy (v x - v y) = d x y

/-- The relaxation value, allowing any finite embedding dimension. -/
def sdpValue (C D : V → V → ℝ) : ℝ :=
  sInf (cost C '' {d | Feasible D d})

theorem sdpValue_le {C D d : V → V → ℝ} (hc : ∀ x y, 0 ≤ C x y)
    (hf : Feasible D d) : sdpValue C D ≤ cost C d := by
  refine csInf_le ?_ ⟨d, hf, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨e, he, rfl⟩
  exact cost_nonneg hc he.1.nonneg

theorem sdpValue_nonneg {C : V → V → ℝ} (hc : ∀ x y, 0 ≤ C x y)
    (D : V → V → ℝ) : 0 ≤ sdpValue C D := by
  apply Real.sInf_nonneg
  rintro _ ⟨d, hd, rfl⟩
  exact cost_nonneg hc hd.1.nonneg

theorem cost_div (W d : V → V → ℝ) (a : ℝ) :
    cost W (fun x y => d x y / a) = cost W d / a := by
  simp only [cost, sum_div, mul_div_assoc]

theorem Valid.div {V : Type} {d : V → V → ℝ} (hd : Valid d) {a : ℝ} (ha : 0 < a) :
    Valid (fun x y => d x y / a) where
  self x := by simp [hd.self x]
  symm x y := by rw [hd.symm x y]
  tri x y z := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (hd.tri x y z) ha.le
  nonneg x y := div_nonneg (hd.nonneg x y) ha.le

variable [DecidableEq V]

theorem valid_cut {V : Type} [DecidableEq V] (S : Finset V) : Valid (cut S) where
  self x := by simp [cut]
  symm x y := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [cut, hx, hy]
  tri x y z := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> by_cases hz : z ∈ S <;>
      norm_num [cut, hx, hy, hz]
  nonneg := cut_nonneg S

/-- Place one side of the cut at zero and the other at the square root
of the reciprocal demand. Their squared distance is the normalized cut. -/
theorem normalized_cut_feasible (D : V → V → ℝ) (S : Finset V)
    (hS : 0 < cost D (cut S)) :
    Feasible D (fun x y => cut S x y / cost D (cut S)) := by
  refine ⟨(valid_cut S).div hS, ?_, 1,
    fun x _ => if x ∈ S then Real.sqrt (1 / cost D (cut S)) else 0, ?_⟩
  · rw [cost_div, div_self hS.ne']
  · intro x y
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
      simp [energy, cut, hx, hy, Real.sq_sqrt hS.le]

/-- Every positive-demand cut upper bounds the relaxation. -/
theorem sdpValue_le_cut (C D : V → V → ℝ) (hc : ∀ x y, 0 ≤ C x y)
    (S : Finset V) (hS : 0 < cost D (cut S)) :
    sdpValue C D ≤ cost C (cut S) / cost D (cut S) := by
  rw [← cost_div]
  exact sdpValue_le hc (normalized_cut_feasible D S hS)

/-- A finite, nonempty family of admissible cuts has a sparsest member. -/
theorem exists_optimal_cut (C D : V → V → ℝ)
    (hcut : ∃ S : Finset V, 0 < cost D (cut S)) :
    ∃ S : Finset V, 0 < cost D (cut S) ∧
      ∀ T : Finset V, 0 < cost D (cut T) →
        cost C (cut S) / cost D (cut S) ≤ cost C (cut T) / cost D (cut T) := by
  let A := univ.filter fun S : Finset V => 0 < cost D (cut S)
  have hA : A.Nonempty := by
    obtain ⟨S, hS⟩ := hcut
    exact ⟨S, mem_filter.mpr ⟨mem_univ _, hS⟩⟩
  obtain ⟨S, hS, hmin⟩ := exists_min_image A (fun S => cost C (cut S) / cost D (cut S)) hA
  exact ⟨S, (mem_filter.mp hS).2, fun T hT => hmin T (mem_filter.mpr ⟨mem_univ _, hT⟩)⟩

/-- Transfer a uniform rounding guarantee to a minimum-sparsity cut.
The proof only needs the existence of a positive-demand cut and never
assumes that the relaxation attains its infimum. -/
theorem optimal_cut_of_rounding (C D : V → V → ℝ) (hc : ∀ x y, 0 ≤ C x y)
    (hcut : ∃ S : Finset V, 0 < cost D (cut S)) (K : ℝ) (hK : 0 < K)
    (hround : ∀ d, Feasible D d → ∃ S : Finset V, 0 < cost D (cut S) ∧
      cost C (cut S) ≤ K * cost C d * cost D (cut S)) :
    ∃ S : Finset V, 0 < cost D (cut S) ∧
      (∀ T : Finset V, 0 < cost D (cut T) →
        cost C (cut S) / cost D (cut S) ≤ cost C (cut T) / cost D (cut T)) ∧
      sdpValue C D ≤ cost C (cut S) / cost D (cut S) ∧
      cost C (cut S) / cost D (cut S) ≤ K * sdpValue C D := by
  obtain ⟨S, hS, hmin⟩ := exists_optimal_cut C D hcut
  refine ⟨S, hS, hmin, sdpValue_le_cut C D hc S hS, (div_le_iff₀' hK).mp ?_⟩
  refine le_csInf ⟨_, _, normalized_cut_feasible D S hS, rfl⟩ ?_
  rintro _ ⟨d, hd, rfl⟩
  obtain ⟨T, hT, hbound⟩ := hround d hd
  exact (div_le_iff₀' hK).mpr ((hmin T hT).trans ((div_le_iff₀ hT).mpr hbound))

/-- Approximation guarantee phrased only in terms of the relaxation value. -/
theorem transfer (C D : V → V → ℝ) (hc : ∀ x y, 0 ≤ C x y) (_hd : ∀ x y, 0 ≤ D x y)
    (hcut : ∃ S : Finset V, 0 < cost D (cut S)) (K : ℝ) (hK : 0 < K)
    (hround : ∀ d, Feasible D d → ∃ S : Finset V, 0 < cost D (cut S) ∧
      cost C (cut S) ≤ K * cost C d * cost D (cut S)) :
    ∃ S : Finset V, 0 < cost D (cut S) ∧
      sdpValue C D ≤ cost C (cut S) / cost D (cut S) ∧
      cost C (cut S) / cost D (cut S) ≤ K * sdpValue C D := by
  obtain ⟨S, hS, _, hbounds⟩ := optimal_cut_of_rounding C D hc hcut K hK hround
  exact ⟨S, hS, hbounds⟩

end SC
