/-
  Regard quantization of the fresh right sides as part of the solve error.
  The first power residual accounts for the uncentered input perturbation.
  All subsequent power steps can use the rounded trajectory directly.
-/
import Algorithms.Cut.Uniform.Trials.Theory.Tape
import Algorithms.Cut.Uniform.Experiment.Theory.Draws

noncomputable section
namespace UniformCut.Grid
open Spectral CutCertificate Observed Voltages

variable {V E : Type} [DecidableEq V] {vs : List V} {es : List E}
  {src dst : E → V} {G : Graph vs es src dst} {q J : ℕ} {τ ε : ℝ}

private theorem shift_system (s : Plan G) (x : V → ℝ) (c : ℝ) (i : V) :
    system vs es src dst s.x.w (fun j => x j + c) i = system vs es src dst s.x.w x i + c := by
  unfold system
  simp only [add_sub_add_right_eq_sub]
  ring

omit [DecidableEq V] in
private theorem zero_dot (vs : List V) (ε : ℝ) :
    dot vs (fun _ => (0:ℝ)) (fun _ => 0) ≤ ε*ε := by
  unfold dot
  rw [total_zero vs _ (by simp)]
  exact mul_self_nonneg ε

private def first (s : Plan G) (d z : V → ℝ) : ℕ → V → ℝ
  | 0 => Tape.power s d 0
  | i+1 => Tape.power s z (i+1)

private def roundedMiss (n : 2 ≤ vs.length) (s : Plan G) (d z : Draw V)
    (no : ¬ Tape.Found s (probes V q J τ) z)
    (nn : 0 ≤ ε)
    (gauss : dot vs (fun i => z.1 i - d.1 i) (fun i => z.1 i - d.1 i) ≤ ε*ε) :
    Miss vs es src dst s.x where
  g := first s d.1 z.1
  residual := fun i v => if i = 0 then z.1 v - d.1 v else 0
  shift := fun i => if i = 0 then Tape.mean vs z.1 - Tape.mean vs d.1 else 0
  τ := ε
  steps := J
  tol := nn
  centered := by
    intro i _
    cases i <;> rw [first] <;> exact Tape.centered n s _ _
  raw := by
    intro i _ v
    cases i with
    | zero =>
      rw [first,first,shift_system]
      simp only [Tape.power,Tape.solve,ite_true]
      ring
    | succ i =>
      simp only [first,Nat.succ_ne_zero,ite_false,add_zero]
      rw [Tape.power,Tape.solve]
  error := by
    intro i _
    cases i with
    | zero => exact gauss
    | succ i => exact zero_dot vs ε
  missed := fun i lt h t => no ⟨i,lt,h,t⟩

omit [DecidableEq V] in
private theorem congr_total {f g : ℕ → ℝ} {xs : List ℕ}
    (same : ∀ i, i ∈ xs → f i = g i) : total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [total,total,same i List.mem_cons_self,ih (fun j hj => same j (List.mem_cons_of_mem _ hj))]

omit [DecidableEq V] in
private theorem congr_median {f g : ℕ → ℝ} {xs : List ℕ}
    (same : ∀ i, i ∈ xs → f i = g i) (m : Sweep.Median xs g) : Sweep.Median xs f := by
  intro b
  have eq : total xs (Sweep.side b f 0) = total xs (Sweep.side b g 0) := by
    apply congr_total
    intro i hi
    simp only [Sweep.side,same i hi]
  rw [eq]
  exact m b

/-- Inactive probe indices can be filled by exact solves. No estimate
    depends on these indices, so no error assumption is needed on them. -/
private def roundedBatch (s : Plan G) (d z : Draw V) (nn : 0 ≤ ε)
    (edge : ∀ e, s.x.w e * ε ≤ s.x.c e)
    (cauchy : ∀ j, j < q →
      dot vs (fun i => z.2 j i - d.2 j i) (fun i => z.2 j i - d.2 j i) ≤ ε*ε) :
    Batch vs es src dst s.x (Tape.estimate s (probes V q J τ) z) where
  probes := List.range q
  g := d.2
  y := fun j => applyP vs s.x.P (if j < q then z.2 j else d.2 j)
  residual := fun j i => if j < q then z.2 j i - d.2 j i else 0
  shift := fun _ => 0
  τ := ε
  tol := nn
  precision := edge
  raw := by
    intro j i
    rw [Tape.solve]
    split <;> ring
  error := by
    intro j
    by_cases hj : j < q
    · simp only [ite_eq_left hj]
      exact cauchy j hj
    · simp only [ite_eq_right hj]
      exact zero_dot vs ε
  median := by
    intro e
    refine congr_median ?_ ((Tape.batch s (probes V q J τ) z).median e)
    intro j hj
    rw [ite_eq_left (List.mem_range.mp hj)]
    rfl

/-- Every missed power test and batch of medians on a rounded input can
    serve as a legal numerical update on the original input. -/
theorem quantized (n : 2 ≤ vs.length) (s : Plan G) (d z : Draw V)
    (no : ¬Tape.Found s (probes V q J τ) z)
    (nn : 0 ≤ ε) (tol : ε ≤ τ) (edge : ∀ e, s.x.w e * ε ≤ s.x.c e)
    (gauss : dot vs (fun i => z.1 i - d.1 i) (fun i => z.1 i - d.1 i) ≤ ε*ε)
    (cauchy : ∀ j, j < q →
      dot vs (fun i => z.2 j i - d.2 j i) (fun i => z.2 j i - d.2 j i) ≤ ε*ε) :
    Tape.MissEvidence s (probes V q J τ) d z := by
  exact ⟨roundedMiss n s d z no nn gauss, roundedBatch s d z nn edge cauchy,
    Tape.mean vs d.1, rfl,rfl,tol,rfl,rfl⟩

end UniformCut.Grid
