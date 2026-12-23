import Applications.Cut.Uniform.Complexity.Theory.InputBits

/-! Transport numerical evidence on a rounded draw to the original one.
The first power residual and the active probe residuals each spend half
the tolerance on rounding and half on the checked solve. -/
noncomputable section
namespace UniformCut.Grid
open Spectral CutCertificate Observed
variable {V E : Type} [DecidableEq V] {vs : List V} {es : List E}
  {src dst : E → V} {G : Graph vs es src dst} (s : Plan G) {ε : ℝ}

omit [DecidableEq V] in
private theorem combine {x y : V → ℝ} (a : dot vs x x ≤ (ε/2)^2)
    (b : dot vs y y ≤ (ε/2)^2) :
    dot vs (fun i => x i + y i) (fun i => x i + y i) ≤ ε*ε := by
  apply (Work.sum_square (x := x) (y := y) (fun _ => rfl)).trans
  linarith

def transportMiss (n : 2 ≤ vs.length) (d z : V → ℝ) (a : Miss vs es src dst s.x)
    (start : a.g 0 = fun i => z i - Tape.mean vs z) (small : a.τ ≤ ε/2)
    (err : dot vs (fun i => z i - d i) (fun i => z i - d i) ≤ (ε/2)^2) :
    Miss vs es src dst s.x where
  g := fun i => if i = 0 then Tape.power s d 0 else a.g i
  residual := fun i v => if i = 0 then z v - d v + a.residual i v else a.residual i v
  shift := fun i => if i = 0 then a.shift i + (Tape.mean vs z - Tape.mean vs d) else a.shift i
  τ := ε
  steps := a.steps
  tol := by linarith [a.tol]
  centered := by
    intro i hi
    split
    · exact Tape.centered n s _ _
    · exact a.centered i hi
  raw := by
    intro i hi v
    simp only [Nat.succ_ne_zero,ite_false]
    by_cases zero : i = 0
    · subst i
      simp only [ite_true,← add_assoc]
      rw [shift_system s (fun j => a.g 1 j + a.shift 0),a.raw 0 hi,start,Tape.power]
      ring
    simpa only [ite_eq_right zero] using a.raw i hi v
  error := by
    intro i hi
    have b := (a.error i hi).trans (show a.τ*a.τ ≤ (ε/2)^2 by
      rw [sq]; exact mul_self_le_mul_self a.tol small)
    by_cases zero : i = 0
    · simp only [ite_eq_left zero]
      exact combine err b
    simp only [ite_eq_right zero]
    exact b.trans (by nlinarith [sq_nonneg ε])
  missed := by
    intro i hi
    simpa only [Nat.succ_ne_zero,ite_false] using a.missed i hi

def transportBatch {estimate : E → ℝ} (d : ℕ → V → ℝ)
    (a : Batch vs es src dst s.x estimate) (small : a.τ ≤ ε/2)
    (edge : ∀ e, s.x.w e * ε ≤ s.x.c e)
    (err : ∀ j ∈ a.probes, dot vs (fun i => a.g j i - d j i)
      (fun i => a.g j i - d j i) ≤ (ε/2)^2) : Batch vs es src dst s.x estimate where
  probes := a.probes
  g := d
  y := fun j => if j ∈ a.probes then a.y j else Voltages.applyP vs s.x.P (d j)
  residual := fun j i => if j ∈ a.probes then a.g j i - d j i + a.residual j i else 0
  shift := a.shift
  τ := ε
  tol := by linarith [a.tol]
  precision := edge
  raw := by
    intro j i
    split
    · rw [a.raw]; ring
    · rw [Tape.solve,add_zero]
  error := by
    intro j
    by_cases hj : j ∈ a.probes
    · simp only [ite_eq_left hj]
      exact combine (err j hj) ((a.error j).trans (by
        rw [sq]; exact mul_self_le_mul_self a.tol small))
    simp only [ite_eq_right hj,dot]
    rw [total_zero vs _ (by simp)]
    exact mul_self_nonneg ε
  median := by
    intro e
    refine congr_median ?_ (a.median e)
    intro j hj
    rw [ite_eq_left hj]

end UniformCut.Grid
