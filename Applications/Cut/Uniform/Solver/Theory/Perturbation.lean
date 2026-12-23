import Applications.Cut.Uniform.Solver.Theory.SDD

/-! Stability of relative energy accuracy under entrywise rounding. -/
noncomputable section
namespace UniformCut.SDD
open Spectral CutCertificate
variable {V E : Type} {vs : List V} {es : List E} {src dst : E → V}
  {d : V → ℝ} {w : E → ℝ} {D W : ℝ}

private theorem square_split (x y z : ℝ) (d : ℝ) (hd : 0 ≤ d) :
    d*((z-x)*(z-x)) ≤ 2*(d*((z-y)*(z-y))) + 2*(d*((y-x)*(y-x))) := by
  linarith only [mul_nonneg hd (sq_nonneg (z-y-(y-x)))]

theorem energy_split (vs : List V) (es : List E) (src dst : E → V)
    (b : Bounds d w 1 D W) (x y z : V → ℝ) :
    let err := fun a c : V → ℝ => energy vs es src dst d w (fun i => a i-c i) (fun i => a i-c i)
    err z x ≤ 2 * err z y + 2 * err y x := by
  have diag := total_mono vs (fun i => square_split (x i) (y i) (z i) (d i) (b.pos i).le)
  have edge := total_mono es (fun e => square_split (x (src e)-x (dst e))
    (y (src e)-y (dst e)) (z (src e)-z (dst e)) (w e) (b.edge e).1)
  rw [total_add,total_scale,total_scale] at diag edge
  have eq (a c : V → ℝ) (i j) : a i-c i-(a j-c j) = a i-a j-(c i-c j) := by ring
  simp only [energy,form,eq z x,eq z y,eq y x]
  linarith only [diag,edge]

theorem Approx.perturb [DecidableEq V] {rhs y z : V → ℝ} {ε δ a : ℝ}
    (solve : Approx vs es src dst d w rhs y ε)
    (g : Graph vs es src dst) (b : Bounds d w 1 D W)
    (floor : ∀ x, applyM vs es src dst d w x = rhs → ∀ i, a ≤ x i)
    (pos : 0 ≤ a) (close : ∀ i, |z i - y i| ≤ δ)
    (budget : upper es D W * δ^2 ≤ ε^2 * a^2) :
    Approx vs es src dst d w rhs z (2*ε) := by
  obtain ⟨x,exactSol,h⟩ := solve
  refine ⟨x,exactSol,?_⟩
  have low : (vs.length:ℝ)*a^2 ≤ energy vs es src dst d w x x := by
    refine le_trans ?_ (energy_bounds g b x).1
    rw [one_mul,← RealCut.count_list,mul_comm,← total_scale]
    apply total_mono
    intro i
    rw [mul_one,← sq]
    exact pow_le_pow_left₀ pos (floor x exactSol i) _
  let v := fun i => z i-y i
  have high : dot vs v v ≤ (vs.length:ℝ)*δ^2 := by
    rw [← RealCut.count_list,mul_comm,← total_scale]
    apply total_mono
    intro i
    rw [mul_one,← sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (close i) _
  have bound : energy vs es src dst d w v v ≤ ε^2 * energy vs es src dst d w x x := by
    calc
      _ ≤ upper es D W * dot vs v v := (energy_bounds g b v).2
      _ ≤ upper es D W * ((vs.length:ℝ)*δ^2) := mul_le_mul_of_nonneg_left high (b.up es).le
      _ = vs.length * (upper es D W * δ^2) := by ring
      _ ≤ vs.length * (ε^2 * a^2) := mul_le_mul_of_nonneg_left budget (by positivity)
      _ = ε^2 * (vs.length*a^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left low (sq_nonneg _)
  apply (energy_split vs es src dst b x y z).trans
  unfold v at bound
  linarith only [bound,h]

end UniformCut.SDD
