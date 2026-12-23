import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Group.Prod

/-!
# Preconditioned conjugate gradient

Use the Hestenes–Stiefel recurrence with a preconditioner applied to each
residual. Store the previous direction and previous preconditioned residual
product. At the first step the old product is zero, so total field division
sets the direction multiplier to zero. An exact solution remains fixed.
-/
namespace MatrixAlgorithms.ConjugateGradient

structure State (K V : Type*) where
  x : V
  r : V
  p : V
  prev : K

variable {K V σ : Type*} [Field K] [Add V] [Sub V] [SMul K V]
  (dot : V → V → K)

def prepare (s : State K V) (z : V) : K × V :=
  let g := dot s.r z
  (g, z + (g / s.prev) • s.p)

def finish (s : State K V) (g : K) (p w : V) : State K V :=
  let a := g / dot w p
  ⟨s.x + a • p, s.r - a • w, p, g⟩

/-- The initial matrix query forms the residual. Every iteration invokes B
on the residual, then A on the new search direction. -/
def runWith (f g : V → σ → V × σ) (b x : V) (k : ℕ) (u : σ) : State K V × σ :=
  let (y,t) := f x u
  let step := fun q : State K V × σ =>
    let (z,v) := g q.1.r q.2
    let (ρ,p) := prepare dot q.1 z
    let (w,s) := f p v
    (finish dot q.1 ρ p w, s)
  step^[k] (⟨x, b - y, x, 0⟩, t)

variable (A B : V → V) (b x : V)

def iterate (k : ℕ) : State K V :=
  (runWith dot (fun y u => (A y, u)) (fun y u => (B y, u)) b x k ()).1

def step (s : State K V) : State K V :=
  let (g,p) := prepare dot s (B s.r)
  finish dot s g p (A p)

theorem iterate_zero : iterate dot A B b x 0 = ⟨x, b - A x, x, 0⟩ := rfl

theorem iterate_succ (k : ℕ) :
    iterate dot A B b x (k+1) = step dot A B (iterate dot A B b x k) := by
  simp only [iterate, runWith, Function.iterate_succ_apply', step]

theorem runWith_queries (k : ℕ) :
    runWith dot (fun y u => (A y, u + (1, 0))) (fun y u => (B y, u + (0, 1)))
      b x k (0 : ℕ × ℕ) = (iterate dot A B b x k, (k+1,k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ]
    simp only [runWith, Function.iterate_succ_apply', step] at ih ⊢
    rw [ih]
    rfl

end MatrixAlgorithms.ConjugateGradient
