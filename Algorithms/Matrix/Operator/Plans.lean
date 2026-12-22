import Algorithms.Matrix.Operator.Sandwich
import Algorithms.Matrix.Operator.Adjoint
import Algorithms.Matrix.Operator.Query

/-!
# Compose, query and price a linear operator

`A.comp B` applies B first. Pair it with `Chain.of a b` in the same
outer-to-inner order. The action and cost lemmas simplify without unfolding
any instruction code. A second call may depend on the first result.
Use `Plan.correct` for explicit buffers, `Plan.query_call` for an encoded
prefix, `Plan.query_run` through halt, and `Plan.query_work` for big O.
-/
namespace MatrixAlgorithms.Operator
noncomputable section
variable {F G : Shape} {m n : ℕ} (A : Plan F) (B : Plan G)

/-- Supply data in the same order as `A.comp B`. -/
def Chain.of {k : ℕ} (a : F m k) (b : G k n) : Chain F G m n := ⟨k,b,a⟩

/-- Package a square operand and its shift for `Plan.shift`. -/
def shiftInput (a : F n n) (μ : ℝ) : F n n × ℝ × PLift (n = n) := (a,μ,⟨rfl⟩)

@[simp] theorem Family.plan_action (X : Family F) (a : F m n) :
    X.plan.action a = X.action a := rfl

@[simp] theorem Plan.action_comp (z : Chain F G m n) :
    (A.comp B).action z = (A.action z.outer).comp (B.action z.inner) := rfl

@[simp] theorem Plan.action_add (z : F m n × G m n) :
    (A.add B).action z = A.action z.1 + B.action z.2 := rfl

@[simp] theorem Plan.action_scale (z : ℝ × F m n) :
    A.scale.action z = z.1 • A.action z.2 := rfl

@[simp] theorem Plan.action_shift (a : F n n) (μ : ℝ) :
    A.shift.action (shiftInput a μ) = A.action a + μ • LinearMap.id := rfl

@[simp] theorem Family.plan_cost (X : Family F) (a : F m n) (x : Vec n) :
    X.plan.cost a x = X.cost a x := rfl

@[simp] theorem Plan.cost_comp (z : Chain F G m n) (x : Vec n) :
    (A.comp B).cost z x = B.cost z.inner x + A.cost z.outer (B.action z.inner x) + 7*m + 60 :=
  rfl

@[simp] theorem Plan.cost_add (z : F m n × G m n) (x : Vec n) :
    (A.add B).cost z x = A.cost z.1 x + B.cost z.2 x + 10*m + 59 := rfl

@[simp] theorem Plan.cost_scale (z : ℝ × F m n) (x : Vec n) :
    A.scale.cost z x = A.cost z.2 x + 8*m + 26 := rfl

@[simp] theorem Plan.cost_shift (z : F m n × ℝ × PLift (m = n)) (x : Vec n) :
    A.shift.cost z x = A.cost z.1 x + 25*m + 88 := by
  change A.cost z.1 x + (7*m+3+8*m+26) + 10*m+59 = _
  omega

@[simp] theorem Plan.cost_sandwich (C : Plan (fun m n => F n m))
    (same : ∀ {m n} (a : F m n), C.cells a = A.cells a) (z : Sandwich F G m n) (x : Vec n) :
    (A.sandwich B C same).cost z x =
      A.cost z.a x + B.cost z.d (A.action z.a x) + 7*z.k + 60 +
      C.cost z.a (B.action z.d (A.action z.a x)) + 7*m + 60 := rfl

@[simp] theorem diagonal_cost (z : Diag m n) (x : Vec n) : diagonal.cost z x = 10*m+4 := rfl
@[simp] theorem unit_cost (z : PLift (m = n)) (x : Vec n) : unit.cost z x = 7*m+3 := rfl
@[simp] theorem rows_cost (z : Dense.Mat m n) (x : Vec n) : rows.cost z x = m*(9*n+11)+7 := rfl
@[simp] theorem triples_cost (z : Entries m n) (x : Vec n) :
    triples.cost z x = 4*m+16*z.1+15 := rfl
@[simp] theorem transpose_cost (z : Entries n m) (x : Vec n) :
    triplesTranspose.cost z x = 4*m+16*z.1+18 := rfl

end
end MatrixAlgorithms.Operator
