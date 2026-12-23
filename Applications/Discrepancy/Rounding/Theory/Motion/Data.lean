import Applications.Discrepancy.Analysis.Theory.Rounded

/-! Both coordinates of a rounded motion. The second increment
contains the curvature correction before rounding. -/
namespace MatrixDiscrepancy.Algorithm.Motion
open StepCount
noncomputable section

variable {n w k i B : ℕ} {x r h u z : ℚ}

structure Velocity where
  k : ℕ
  x : ℚ
  r : ℚ
  h : ℚ
  u : ℚ
  pos : 1 ≤ r
  hx : |h| ≤ 1
  hu : |u| ≤ 1

def dt (k : ℕ) : ℚ := 1/2^k
def mass (r h u : ℚ) := r*h^2+4*u^2/r
def change (k : ℕ) (r h u : ℚ) := dt k*u-(dt k)^2/24*mass r h u

def move (a : Velocity) :=
  (a.x+rndRat a.k (dt a.k*a.h),a.r+rndRat a.k (change a.k a.r a.h a.u))

theorem advance (a : Velocity) :
    ((move a).1 : ℝ) = a.x + rnd a.k (step a.k*a.h) ∧
    ((move a).2 : ℝ) = a.r + rnd a.k (trialScale a.r a.h a.u (step a.k)-a.r) := by
  have eq : (change a.k a.r a.h a.u : ℝ) =
      trialScale a.r a.h a.u (step a.k)-a.r := by
    simp [change,dt,step,mass,trialMass,trialScale]
    ring
  simp only [move,Rat.cast_add,rndRat_cast,eq,Rat.cast_mul]
  simp [dt,step]

theorem round_eq_div (k : ℕ) (z : ℚ) :
    (⌊z*(meshDenom k : ℚ)+1/2⌋ : ℚ) / meshDenom k = rndRat k z := by
  rw [rndRat,rationalIndex,round_eq,Rat.mkRat_eq_divInt,Rat.divInt_eq_div]
  simp

def mag (a : Velocity) := ⌈a.r⌉₊+6
def bound (a : Velocity) := mag a * meshDenom a.k
def height (a : Velocity) := 3*a.k+Nat.clog 2 (mag a+1)

theorem log_bound (a : Velocity) : Nat.clog 2 (bound a+1) ≤ height a := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2),height,pow_add,bound,mul_comm]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1 < 2) (mag a+1)))
  rw [Nat.mul_add,Nat.mul_one,meshDenom]
  exact Nat.add_le_add_left (Nat.two_pow_pos _) _

end
end MatrixDiscrepancy.Algorithm.Motion
