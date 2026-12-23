import Algorithms.Laplacian.Schur.Theory.Partial
import Algorithms.Solvers.Factorization.Theory.Rational

/-!
# Executable Schur prefixes

Use the same pivots and edit generator as in the real analysis. Materialize
the matrix after every step to avoid recomputing previous Schur complements.
Prepend the new edits in reverse order, then reverse once to prepare the
two triangular passes. A prepared level contains only its query data.
-/
namespace GraphAlgorithms.Schur.Rational
open Matrix MatrixAlgorithms.SparseFactor MatrixAlgorithms.SparseFactor.Rational
open MatrixAlgorithms.RationalVector
variable {n k : ℕ} (A : Mat n ℚ) (l : List (Fin n))

/-- Materialize all entries even when the input is an unevaluated expression.
The result type must be an array. Returning a function can cause Lean to
eta-expand the definition and rebuild the table on each entry access. -/
structure Table (n : ℕ) where
  rows : Vector (Vector ℚ n) n

def store : Table n := ⟨Vector.ofFn (fun i => Vector.ofFn (A i))⟩

def Table.matrix (t : Table n) : Mat n ℚ :=
  Matrix.of fun i j => t.rows[i.val][j.val]

theorem store_eq : (store A).matrix = A := by
  ext i j
  simp [store,Table.matrix]

noncomputable def real : Mat n := A.map (Rat.castHom ℝ)

theorem separate_real (i : Fin n) :
    real (separate A i) = separate (real A) i := by
  ext j k
  by_cases h : j = i
  · by_cases h' : k = i <;> simp [real,separate,h,h']
  simp [real,separate,h,schur]

private theorem record_real (i j : Fin n) :
    (record A i j).map lift = record (real A) i j := by
  by_cases h : j = i
  · simp [record,h]
  by_cases z : A j i = 0
  · simp [record,h,real,z]
  simp [record,h,real,z,lift,coeff]

theorem edits_real (i : Fin n) :
    (edits A i).map lift = edits (real A) i := by
  simp only [edits,List.map_filterMap,record_real]

private structure Accumulator (n : ℕ) where
  data : Table n
  rev : List (Edit n ℚ)

private def Accumulator.matrix (a : Accumulator n) := a.data.matrix

private def step (s : Accumulator n) (i : Fin n) : Accumulator n :=
  ⟨store (separate s.matrix i), (edits s.matrix i).reverse ++ s.rev⟩

private def accumulate := l.foldl step ⟨store A, []⟩

private noncomputable def Accumulator.view (a : Accumulator n) : State n :=
  ⟨real a.matrix, a.rev.reverse.map lift⟩

private theorem step_view (s : Accumulator n) (i : Fin n) :
    (step s i).view = advance s.view i := by
  simp only [step,Accumulator.view,advance,store_eq,separate_real,List.reverse_append,
    List.reverse_reverse,List.map_append,edits_real,Accumulator.matrix]

private theorem accumulated : (accumulate A l).view = build (real A) l := by
  induction l using List.reverseRecOn with
  | nil => simp [accumulate,Accumulator.view,build,store_eq,Accumulator.matrix]
  | append_singleton l i ih =>
    rw [build_append,← ih]
    simp [accumulate,step_view]


private def Accumulator.passes (a : Accumulator n) : Prepared n :=
  prepare a.rev.reverse (fun i => a.matrix i i)

/-- Dense factorization followed by sparse forwards and backwards passes. -/
def terminal : Prepared n := (accumulate A l).passes

theorem terminal_embed (v : Vector ℚ n) :
    embed ((terminal A l).action v) =
      action (build (real A) l).ops (pivots (build (real A) l)) (embed v) := by
  rw [terminal,Accumulator.passes,action_embed,← accumulated]
  rfl

/-- A prepared level stores k by k query coefficients, sparse triangular
passes, and lookup tables in both directions for the surviving vertices. -/
structure Level (n k : ℕ) where
  data : Table k
  passes : Prepared n
  gather : Vector (Fin n) k
  scatter : Vector (Option (Fin k)) n

def Level.matrix (s : Level n k) : Mat k ℚ := s.data.matrix

variable (e : Fin k ≃ {i : Fin n // i ∉ l})

def level : Level n k :=
  let a := accumulate A l
  ⟨store (a.matrix.submatrix (fun i => e i) (fun i => e i)), a.passes,
   Vector.ofFn (fun i => (e i).val),
   Vector.ofFn (fun i => if h : i ∈ l then none else some (e.symm ⟨i,h⟩))⟩

theorem level_real : real (level A l e).matrix = Partial.reduced (real A) l e := by
  rw [Partial.reduced,← accumulated]
  simp only [Level.matrix,level,store_eq]
  rfl

def Level.restrict (s : Level n k) (v : Vector ℚ n) : Vector ℚ k :=
  Vector.ofFn fun i : Fin k => v[s.gather[i.val].val]

def Level.combine (s : Level n k) (v : Vector ℚ n) (u : Vector ℚ k) : Vector ℚ n :=
  Vector.ofFn fun i : Fin n =>
    match s.scatter[i.val] with
    | none => v[i.val] * s.passes.reciprocal[i.val]
    | some j => u[j.val]

/-- Run the smaller solver between the two triangular passes. -/
def Level.query (s : Level n k) (f : Vector ℚ k → Vector ℚ k) (b : Vector ℚ n) :=
  let v := execute s.passes.front b
  let u := f (s.restrict v)
  execute s.passes.back (s.combine v u)

theorem restrict_embed (v : Vector ℚ n) :
    embed ((level A l e).restrict v) = Partial.gather l e (embed v) := by
  funext i
  simp [Level.restrict,level,embed,Partial.gather]

theorem combine_embed (v : Vector ℚ n) (u : Vector ℚ k) :
    embed ((level A l e).combine v u) =
      Partial.scatter (real A) l e (embed v) (embed u) := by
  funext i
  rw [Partial.scatter,← accumulated]
  by_cases h : i ∈ l <;>
    simp [Level.combine,level,Accumulator.passes,prepare,Accumulator.view,real,
      embed,h,div_eq_mul_inv]

open MatrixAlgorithms (Vec)

/-- The executable lift implements precisely the real linear map. -/
theorem query_embed {f : Vector ℚ k → Vector ℚ k} {B : Vec k →ₗ[ℝ] Vec k}
    (hf : ∀ v, embed (f v) = B (embed v)) (b : Vector ℚ n) :
    embed ((level A l e).query f b) = Partial.lift (real A) l e B (embed b) := by
  rw [Level.query,execute_embed,combine_embed,hf,restrict_embed,execute_embed]
  simp only [level,Accumulator.passes,prepare,lift_transposed]
  rw [Partial.lift,← accumulated]
  rfl


/-- Full elimination on a consistent rational network solves the
embedded system, even with singular pivots or repeated vertices. -/
theorem terminal_solve (network : Network (real A)) (done : Complete l)
    (b : Vector ℚ n) (sol : ∃ z, real A *ᵥ z = embed b) :
    product A ((terminal A l).action b) = b := by
  have eq : embed (product A ((terminal A l).action b)) = embed b := by
    rw [product_embed,terminal_embed]
    exact solve_consistent network done sol
  ext i hi
  exact Rat.cast_injective (α := ℝ) (congrFun eq ⟨i,hi⟩)


private theorem generated_size :
    (accumulate A l).rev.reverse.length = (build (real A) l).ops.length := by
  rw [← accumulated]
  simp [Accumulator.view]

theorem terminal_size :
    (terminal A l).front.length = (build (real A) l).ops.length :=
  generated_size A l

theorem level_size :
    (level A l e).passes.front.length = (build (real A) l).ops.length :=
  generated_size A l

end GraphAlgorithms.Schur.Rational
