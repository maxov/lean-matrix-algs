import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Preconditioned Chebyshev semi-iteration

Each step applies A once to the current vector and B once to the resulting
residual. A state parameter allows either pure operators or measured queries.
Only two iterates and two normalization factors persist between steps.
All coefficients use field operations, including when the spectral interval
has width zero. The square roots in the analysis do not occur in the code.
-/
namespace MatrixAlgorithms.Chebyshev

structure State (K V : Type*) where
  prev : V
  curr : V
  last : K
  weight : K

variable {K V σ : Type*} [Field K] [Add V] [Sub V] [SMul K V]

/-- First correction from an arbitrary initial point. -/
def start (x corr : V) (m M : K) : State K V :=
  ⟨x, x + (M + m)⁻¹ • ((2 : K) • corr), 1, M + m⟩

/-- Use the preconditioned residual at the current point to advance both recurrences. -/
def advance (u : State K V) (corr : V) (m M : K) : State K V :=
  let c := (M - m)^2 * u.last
  let d := 2 * (M + m) * u.weight - c
  ⟨u.curr, u.curr + d⁻¹ • ((4 * u.weight) • corr + c • (u.curr - u.prev)), u.weight, d⟩

variable (f g : V → σ → V × σ) (b x : V) (m M : K)

/-- The first correction followed by k further steps. The state σ is threaded
through both queries in order. -/
def runWith (k : ℕ) (s : σ) : State K V × σ :=
  let (a, t) := f x s
  let (c, w) := g (b - a) t
  let step := fun p : State K V × σ =>
    let (a, t) := f p.1.curr p.2
    let (c, w) := g (b - a) t
    (advance p.1 c m M, w)
  step^[k] (start x c m M, w)

/-- The zero-step case avoids all operator queries. -/
def solveWith : ℕ → σ → V × σ
  | 0, s => (x, s)
  | k+1, s => let (u, t) := runWith f g b x m M k s; (u.curr, t)

variable (A B : V → V)

/-- The ordinary solver takes pure operator actions. -/
def solve (b x : V) (m M : K) (k : ℕ) : V :=
  (solveWith (fun y u => (A y, u)) (fun y u => (B y, u)) b x m M k ()).1

/-- The normalization factors are scaled Chebyshev values at M+m. -/
def weight (m M : K) : ℕ → K
  | 0 => 1
  | 1 => M + m
  | k+2 => 2 * (M + m) * weight m M (k+1) - (M - m)^2 * weight m M k

theorem runWith_spec (a d : V → σ → σ)
    (hf : ∀ y s, f y s = (A y, a y s)) (hg : ∀ y s, g y s = (B y, d y s))
    (k : ℕ) (s : σ) :
    (runWith f g b x m M k s).1 =
      ⟨solve A B b x m M k, solve A B b x m M (k+1), weight m M k, weight m M (k+1)⟩ := by
  have same (i : ℕ) :
      (runWith f g b x m M i s).1 =
      (runWith (fun y u => (A y, u)) (fun y u => (B y, u)) b x m M i ()).1 := by
    induction i with
    | zero => simp [runWith, hf, hg]
    | succ i ih =>
      unfold runWith at ih ⊢
      simp only [Function.iterate_succ_apply', hf, hg] at ih ⊢
      rw [ih]
  rw [same]
  induction k with
  | zero => rfl
  | succ i ih =>
    simp only [runWith, Function.iterate_succ_apply'] at ih ⊢
    conv => rhs; arg 2; simp only [solve, solveWith, runWith, Function.iterate_succ_apply']; rw [ih]
    rw [ih, weight]
    rfl

theorem solve_zero : solve A B b x m M 0 = x := rfl

theorem solve_one :
    solve A B b x m M 1 = x + (M + m)⁻¹ • ((2 : K) • B (b - A x)) := rfl

theorem solve_succ_succ (k : ℕ) :
    solve A B b x m M (k+2) =
      let y := solve A B b x m M (k+1)
      y + (weight m M (k+2))⁻¹ •
        ((4 * weight m M (k+1)) • B (b - A y) +
          ((M - m)^2 * weight m M k) • (y - solve A B b x m M k)) := by
  have h := runWith_spec (fun y u => (A y, u)) (fun y u => (B y, u)) b x m M A B
    (fun _ u => u) (fun _ u => u) (fun _ _ => rfl) (fun _ _ => rfl) k ()
  conv => lhs; simp only [solve, solveWith, runWith, Function.iterate_succ_apply']
  simp only [runWith] at h
  rw [h, weight]
  rfl

/-- Charge the supplied prices on the actual iterates and residuals. For
example, using prices (1,0) and (0,1) counts the two operators separately. -/
theorem solveWith_cost {C : Type*} [AddCommMonoid C] (a d : V → C) (k : ℕ) (s : C) :
    solveWith (fun y u => (A y, u + a y)) (fun y u => (B y, u + d y)) b x m M k s =
      (solve A B b x m M k, s + ∑ i ∈ Finset.range k,
        let y := solve A B b x m M i
        a y + d (b - A y)) := by
  let f := fun (y : V) (u : C) => (A y, u + a y)
  let g := fun (y : V) (u : C) => (B y, u + d y)
  have h (i : ℕ) := runWith_spec f g b x m M A B (fun y u => u + a y) (fun y u => u + d y)
    (fun _ _ => rfl) (fun _ _ => rfl) i s
  induction k with
  | zero => simp [solveWith, solve_zero]
  | succ i ih =>
    have hv := congrArg State.curr (h i)
    refine Prod.ext hv ?_
    rw [Finset.sum_range_succ]
    cases i with
    | zero => simp [solveWith, runWith, solve_zero, add_assoc]
    | succ j =>
      have ht := congrArg Prod.snd ih
      have hu := h j
      simp only [f, g, solveWith, runWith, Function.iterate_succ_apply'] at hu ht ⊢
      rw [hu, ht]
      simp only [add_assoc]

end MatrixAlgorithms.Chebyshev
