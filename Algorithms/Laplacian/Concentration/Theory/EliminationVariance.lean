import Algorithms.Laplacian.Concentration.Theory.MatrixVariance
import Algorithms.Laplacian.Elimination.Theory.SampledFactor

/-! Telescope the matrix variance estimate over the finite elimination law.
The bound applies even to paths whose earlier errors were large. -/
namespace GraphAlgorithms.Elim
open MatrixAlgorithms (Vec)
noncomputable section
open Finset GraphAlgorithms.Schur MatrixAlgorithms.SparseFactor
variable {n m d r : ℕ} {G : Graph n m} {U : Fin d → Vec n}
  {V : Finset (Fin n)} {a : Store n} {l : List (Fin n)} {E : Mat n}

theorem remaining_variance {c : ℕ} (X : Fin c → Vec n)
    (norm : Normalized G U) (light : Bounded G r a.edges)
    (valid : Valid G.lap l a E) (zero : ∀ k ∈ V, a.diag k = 0)
    (f : Store n → ℝ)
    (terminal : ∀ z o D, Valid G.lap (o ++ l) z D → (∀ i, i ∈ o ↔ i ∈ V) →
      f z ≤ (r:ℝ) * actionSquare X U D) :
    Elim.run V a f ≤ reserve X U r V.card a E := by
  induction V using Finset.strongInductionOn generalizing a l E with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl|ne
    · simpa [run_empty,reserve,harmonic] using terminal a [] E valid (by simp)
    rw [unfold_run ne]
    refine le_trans ?_ (next_reserve X norm light ne zero E)
    refine div_le_div_of_nonneg_right (sum_le_sum fun k hk => ?_) (Nat.cast_nonneg _)
    refine Moment.mono (weights_pos a.edges k) fun t => ?_
    apply ih _ (erase_ssubset hk) (light.update k t) (valid.next k t)
    · intro i hi
      obtain ⟨h,mem⟩ := mem_erase.mp hi
      simpa [Store.step,h] using zero i mem
    intro z o D hv mem
    apply terminal z (o ++ [k]) D (by simpa using hv)
    intro i
    simp only [List.mem_append,List.mem_singleton,mem,mem_erase]
    grind

/-- An operator second-moment estimate tested on any fixed family.
For one vector x the expected squared error in energy coordinates costs
at most 2 H_|V| times its input energy divided by r. -/
theorem action_variance {c : ℕ} (X : Fin c → Vec n) (norm : Normalized G U)
    (hr : 0 < r) (V : Finset (Fin n)) (f : Store n → ℝ)
    (terminal : ∀ z l D, Valid G.lap l z D → (∀ i, i ∈ l ↔ i ∈ V) →
      f z ≤ (r:ℝ) * actionSquare X U D) :
    Elim.run V (initial (split G r hr)) f ≤ 2 * harmonic V.card * mass X (split G r hr) := by
  have valid := start (split G r hr)
  rw [split_lap] at valid
  have h := remaining_variance X norm (split_bounded G r hr) valid (V := V)
    (fun _ _ => rfl) f (fun z o D hv => terminal z o D (by simpa using hv))
  simpa [reserve,initial,actionSquare,form] using h

theorem total_variance (norm : Normalized G U) (hr : 0 < r) (V : Finset (Fin n))
    (f : Store n → ℝ)
    (terminal : ∀ z l D, Valid G.lap l z D → (∀ i, i ∈ l ↔ i ∈ V) →
      f z ≤ (r:ℝ) * potential U D) :
    Elim.run V (initial (split G r hr)) f ≤ 2 * harmonic V.card * d := by
  have h := action_variance U norm hr V f terminal
  rwa [mass_split G norm] at h

/-- An observable relative error condition on the factor before doubling
its pivots. It quantifies over all vectors at once. -/
def Accurate (A : Mat n) (z : Store (n+1)) : Prop :=
  ∀ x, let y := MatrixAlgorithms.SparseFactor.run (transposed (z.ops.filterMap project)) x
       |diagEnergy (fun i => z.diag i.succ) x - quad A y| ≤ quad A y / 2

theorem accurate_iff {z : Store (n+1)} {A E : Mat n}
    (eq : ∀ x, quad (A+E) (MatrixAlgorithms.SparseFactor.run (transposed (z.ops.filterMap project)) x) =
      diagEnergy (fun i => z.diag i.succ) x) :
    Accurate A z ↔ Small A E := by
  have diff (x) : diagEnergy (fun i => z.diag i.succ) x -
      quad A (MatrixAlgorithms.SparseFactor.run (transposed (z.ops.filterMap project)) x) =
      quad E (MatrixAlgorithms.SparseFactor.run (transposed (z.ops.filterMap project)) x) := by
    rw [← eq]
    simp only [quad,Matrix.add_mulVec,dotProduct_add,add_sub_cancel_left]
  constructor
  · intro good y
    obtain ⟨x,rfl⟩ := onto (transposed (z.ops.filterMap project)) y
    rw [← diff]; exact good x
  intro small x
  dsimp only
  rw [diff]
  exact small _

open scoped Classical in
def failureIndicator (P : Prop) : ℝ := if P then 0 else 1

def risk (n r : ℕ) : ℝ := 8 * n * harmonic n / r

/-- A simultaneous bound. The factor n comes from using the squared
Frobenius norm in place of a sharp operator-norm concentration estimate. -/
theorem spectral_failure (G : Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i) (hr : 0 < r) :
    Elim.run (active n) (setup G d pos r hr)
      (fun z => failureIndicator (Accurate (system G d) z)) ≤ risk n r := by
  obtain ⟨U,norm,span⟩ := coordinates G d pos
  let f := fun z : Store (n+1) => failureIndicator (Accurate (system G d) z)
  have bound : Elim.run (active n) (setup G d pos r hr)
      (fun z => 0 + ((r:ℝ)/4) * f z) ≤ 2 * harmonic (active n).card * n := by
    apply total_variance norm hr
    intro z l D v mem
    have nn := mul_nonneg (Nat.cast_nonneg r) (potential_nonneg U D)
    by_cases h : potential U D ≤ 1/4
    · have small := small_of_potential norm span h
      rw [restrict_grounded] at small
      have ok := (accurate_iff (v.completed G d pos mem).2.1).mpr small
      simpa [f,failureIndicator,ok] using nn
    have ff : f z ≤ 1 := by unfold f failureIndicator; split <;> norm_num
    nlinarith only [mul_le_mul_of_nonneg_left ff (Nat.cast_nonneg r),
      mul_le_mul_of_nonneg_left (not_le.mp h).le (Nat.cast_nonneg r)]
  rw [affine,zero_add,active_card] at bound
  rw [risk,le_div_iff₀ (by positivity)]
  change Elim.run (active n) (setup G d pos r hr) f * r ≤ _
  linarith only [bound]

end
end GraphAlgorithms.Elim
