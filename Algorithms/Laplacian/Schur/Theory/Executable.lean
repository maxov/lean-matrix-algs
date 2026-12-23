import Algorithms.Laplacian.Schur.Theory.Rational
import Algorithms.Laplacian.Schur.Theory.Chain
import Algorithms.Solvers.Chebyshev.Theory.RationalStopping

/-!
# Executable recursive Chebyshev preconditioners

At each level eliminate a prefix of the current rational system or of a
comparison network computed from that system. Pass only its reduced matrix to the next
level. The plan fixes the orders, surviving vertex numberings, comparison
functions and tolerances. Preparing the plan computes all
coefficients, lookup tables, and inner stopping counts once, before any
query. Local spectral conditions are needed only by the accuracy theorem.
-/
namespace GraphAlgorithms.Schur.Rational
open Matrix MatrixAlgorithms MatrixAlgorithms.RationalVector
open MatrixAlgorithms.Chebyshev (energy inverseAction)
open MatrixAlgorithms.Chebyshev.Rational (Target)
variable {n k : ℕ}

/-- At a nested level use `id` to eliminate the system itself, or
`fun _ => B` to use B as a preconditioner. -/
inductive Plan : ℕ → Type
  | direct {n : ℕ} (l : List (Fin n)) : Plan n
  | nested {n k : ℕ} (model : Mat n ℚ → Mat n ℚ) (l : List (Fin n))
      (e : Fin k ≃ {i : Fin n // i ∉ l}) (inner : Target) (child : Plan k) : Plan n

inductive Ready : ℕ → Type
  | direct {n : ℕ} (p : SparseFactor.Rational.Prepared n) : Ready n
  | nested {n k : ℕ} (s : Level n k) (m M : ℚ) (j : ℕ) (child : Ready k) : Ready n

def Plan.prepare : {n : ℕ} → Plan n → Mat n ℚ → Ready n
  | _, .direct l, A => .direct (terminal A l)
  | _, .nested model l e t child, A =>
    let s := level (model A) l e
    .nested s t.m t.M t.count (child.prepare s.matrix)

def Ready.query : {n : ℕ} → Ready n → Vector ℚ n → Vector ℚ n
  | _, .direct p, b => p.action b
  | _, .nested s m M j child, b =>
    s.query (fun y => Chebyshev.solve (product s.matrix) child.query y 0 m M j) b

noncomputable def Plan.view : {n : ℕ} → Plan n → Mat n ℚ → Chain n
  | _, .direct l, A => .direct (real A) l
  | _, .nested model l e t child, A =>
    let B := model A
    .nested (real B) l e (child.view (level B l e).matrix) t.m t.M t.index

private theorem zero_embed : embed (0 : Vector ℚ n) = 0 := by
  funext i
  simp [embed]

/-- The prepared solver agrees on every right-hand side, independently
of ordering, validity of the comparisons and singularity. -/
theorem Plan.query_embed (p : Plan n) (A : Mat n ℚ) (b : Vector ℚ n) :
    embed ((p.prepare A).query b) = (p.view A).action (embed b) := by
  induction p with
  | direct l =>
    rw [prepare,Ready.query,view,Chain.action]
    exact terminal_embed _ _ _
  | nested model l e t child ih =>
    let B := model A
    let S := (level B l e).matrix
    rw [prepare,Ready.query,view,Chain.action]
    apply Rational.query_embed
    intro v
    rw [Chebyshev.Rational.solve_embed (product_embed S) (ih S),zero_embed,
      t.count_eq,Chebyshev.inverseAction_apply]
    rw [← level_real]
    rfl

/-- Prepare one chain, then use it for all outer iterations. -/
def Plan.solve (p : Plan n) (A : Mat n ℚ) (t : Target) (b x : Vector ℚ n) :=
  t.iterate (product (store A).matrix) (p.prepare A).query b x

theorem Plan.approximate (p : Plan n) (A : Mat n ℚ) (t : Target)
    (valid : Chain.Valid (p.view A) (real A) t.m t.M)
    (b x : Vector ℚ n) {z : Vec n} (sol : real A *ᵥ z = embed b) :
    Real.sqrt (energy (real A).mulVecLin (embed (p.solve A t b x)-z)) ≤
      t.ε * Real.sqrt (energy (real A).mulVecLin (embed x-z)) := by
  rw [solve,store_eq]
  exact t.approximate (product_embed A) (p.query_embed A) valid.spectrum _ _ sol


theorem Plan.direct_valid (A : Mat n ℚ) {l : List (Fin n)} (h : Network (real A))
    (done : Complete l) : Chain.Valid ((Plan.direct l).view A) (real A) 1 1 := by
  rw [view]
  exact .direct h done

/-- Certify a prepared level by a comparison before eliminating and
the certificate of the child on the computed smaller matrix. -/
theorem Plan.nested_valid {A : Mat n ℚ} {model : Mat n ℚ → Mat n ℚ} {l : List (Fin n)}
    {e : Fin k ≃ {i : Fin n // i ∉ l}} {t : Target} {child : Plan k} {a b : ℝ}
    (h : Network (real (model A))) (pos : 0 < a) (ord : a ≤ b) (small : t.ε < 1)
    (symm : ∀ x y, dotProduct (real A *ᵥ x) y = dotProduct (real A *ᵥ y) x)
    (compare : ∀ x, a * energy (real (model A)).mulVecLin x ≤ energy (real A).mulVecLin x ∧
      energy (real A).mulVecLin x ≤ b * energy (real (model A)).mulVecLin x)
    (inner : let S := (level (model A) l e).matrix
             Chain.Valid (child.view S) (real S) t.m t.M) :
    Chain.Valid ((Plan.nested model l e t child).view A) (real A)
      (a*(1-(t.ε:ℝ))) (b*(1+(t.ε:ℝ))) := by
  dsimp only at inner
  rw [level_real] at inner
  rw [view]
  exact .nested h pos ord t.tolerance (by exact_mod_cast small)
    symm compare inner t.positive t.ordered

theorem Plan.same_valid {A : Mat n ℚ} {l : List (Fin n)}
    {e : Fin k ≃ {i : Fin n // i ∉ l}} {t : Target} {child : Plan k}
    (h : Network (real A)) (small : t.ε < 1)
    (inner : let S := (level A l e).matrix
             Chain.Valid (child.view S) (real S) t.m t.M) :
    Chain.Valid ((Plan.nested id l e t child).view A) (real A)
      (1-(t.ε:ℝ)) (1+(t.ε:ℝ)) := by
  have symm (x y : Vec n) : dotProduct (real A *ᵥ x) y = dotProduct (real A *ᵥ y) x := by
    have eq : (real A)ᵀ = real A := Matrix.ext fun i j => h.symm j i
    rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,eq]
  simpa only [one_mul] using nested_valid (model := id) (l := l) (e := e)
    (child := child) (t := t) h zero_lt_one le_rfl small symm (by simp) inner

end GraphAlgorithms.Schur.Rational
