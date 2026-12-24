import Algorithms.Solvers.Ellipsoid.Theory.Forward
import Algorithms.Solvers.Ellipsoid.Theory.Strong
import Algorithms.Solvers.Ellipsoid.Theory.Reverse

/-! Exact rational examples of feasibility, optimization, and separation.
An extremal point of the interval can also be computed directly, giving
an independent optimizer for the reverse reduction. -/
namespace Tests.Ellipsoid
open MatrixAlgorithms.Ellipsoid

/-- The retained-ball guarantee uses a quadratic budget at any fixed scale. -/
example {d b : ℕ} {R : ℚ} {ρ : ℝ} {K : (Fin d → ℝ) → Prop}
    {v : Fin d → ℝ} {oracle : Oracle d}
    (hd : 0 < d) (pos : 0 < R) (rp : 0 < ρ)
    (scale : (R:ℝ) ≤ 2^b * ρ) (sep : Separates oracle K)
    (inside : ∀ x, (x-v) ⬝ᵥ (x-v) ≤ ρ^2 → K x ∧ x ⬝ᵥ x ≤ (R:ℝ)^2) :
    ∃ c, solve oracle R (2048 * d * d * (b + 1)) = some c :=
  solve_complete hd pos rp scale sep inside

#guard tick 10 25 3 == 6
#guard direction ![-3,4] 0 == -307/512
#guard direction ![-3,4] 1 == 409/512
#guard direction ![0,0] 0 == 0

private def interval : Oracle 1 := fun x =>
  if x 0 < 1/128 then some ![-1] else if 1 < x 0 then some ![1] else none

private def value (x : Option (Fin 1 → ℚ)) := x.map (· 0)

#guard value (solve interval 2 1) == none
#guard value (solve interval 2 2) == some (1/64)
#guard value (optimize interval ![0] 2 3) == some (1/64)
#guard value (optimize interval ![1] 2 3) == some (1/64 + 4081/262144)
#guard value (optimize interval ![-1] 2 3) == some (1/64)

private def extremes : Oracle 1 := fun p => if 0 ≤ p 0 then some ![1] else some ![1/128]

#guard value (separate extremes (1/1000) 2 ![2]) == some 1
#guard value (separate extremes (1/1000) 2 ![-1]) == some (-1)
#guard value (separate extremes (1/1000) 4 ![1/2]) == none
#guard value (separate (fun _ => none) (1/1000) 1 ![1/2]) == some 1

private def region (x : Fin 1 → ℝ) := 1/128 ≤ x 0 ∧ x 0 ≤ 1

private theorem cuts : Separates interval region := by
  intro c a cut x hx
  unfold region at hx
  unfold interval at cut
  split at cut
  next h =>
    cases cut
    have lt := Rat.cast_lt (K := ℝ) |>.mpr h
    push_cast at lt
    refine ⟨fun e => by simpa using congrFun e 0,?_⟩
    simp [embed,dotProduct]
    linarith
  next =>
    split at cut
    next h =>
      cases cut
      have lt := Rat.cast_lt (K := ℝ) |>.mpr h
      push_cast at lt
      refine ⟨fun e => by simpa using congrFun e 0,?_⟩
      simp [embed,dotProduct]
      linarith
    · contradiction

example : ∃ c, solve interval 2 (iterations 1 3) = some c := by
  apply solve_complete (by decide) (by norm_num) (show (0:ℝ) < 1/4 by norm_num)
    (by norm_num) cuts (v := ![1/2])
  intro x hx
  norm_num [region,dotProduct,Fin.sum_univ_one] at hx ⊢
  constructor
  · constructor <;> nlinarith
  · nlinarith

end Tests.Ellipsoid
