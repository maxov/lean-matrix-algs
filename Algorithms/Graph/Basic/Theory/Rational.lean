import Algorithms.Graph.Basic.Theory
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Algebra.BigOperators.Fin

/-! Coalesce a rational coordinate graph into a dense row-major Laplacian.
A loop contributes four updates which cancel. Repeated and reversed
records all accumulate into the same two symmetric off-diagonal cells. -/
namespace GraphAlgorithms

structure RationalGraph (n m : ℕ) where
  src : Vector (Fin n) m
  dst : Vector (Fin n) m
  weight : Vector ℚ m
  nonneg : ∀ i : Fin m, 0 ≤ weight[i.val]

end GraphAlgorithms
namespace GraphAlgorithms.RationalGraph
open Matrix
variable {n m : ℕ} (G : RationalGraph n m)

noncomputable def graph : Graph n m :=
  ⟨(fun i => G.src[i.val]),(fun i => G.dst[i.val]),(fun i => (G.weight[i.val]:ℝ)),
    (fun i => by exact_mod_cast G.nonneg i)⟩

abbrev Dense (n : ℕ) := Vector ℚ (n*n)

def matrix (v : Dense n) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => v[(finProdFinEquiv (i,j)).val]

private def add (v : Dense n) (i j : Fin n) (w : ℚ) :=
  let p := finProdFinEquiv (i,j)
  v.set p.val (v[p.val]+w)

private theorem add_entry (v : Dense n) (i j x y : Fin n) (w : ℚ) :
    matrix (add v i j w) x y = matrix v x y + (if x = i ∧ y = j then w else 0) := by
  simp only [matrix,of_apply,add,Vector.getElem_set]
  by_cases eq : finProdFinEquiv (i,j) = finProdFinEquiv (x,y)
  · have ⟨a,b⟩ := Prod.mk.inj (finProdFinEquiv.injective eq)
    simp [a,b]
  have diff : (finProdFinEquiv (i,j)).val ≠ (finProdFinEquiv (x,y)).val :=
    fun h => eq (Fin.ext h)
  have miss : ¬(x = i ∧ y = j) := by rintro ⟨rfl,rfl⟩; exact eq rfl
  simp only [ite_eq_right diff,ite_eq_right miss,add_zero]

private def scatter (v : Dense n) (i j : Fin n) (w : ℚ) :=
  add (add (add (add v i i w) j j w) i j (-w)) j i (-w)

private def step (a : Dense n × ℕ) (e : Fin m) :=
  (scatter a.1 G.src[e.val] G.dst[e.val] G.weight[e.val],a.2+4)

private theorem scatter_entry (v : Dense n) (i j x y : Fin n) (w : ℚ) :
    (matrix (scatter v i j w) x y : ℝ) = matrix v x y +
      ((if x = i then 1 else 0) - (if x = j then 1 else 0)) *
        ((w:ℝ) * ((if y = i then 1 else 0) - (if y = j then 1 else 0))) := by
  simp only [scatter,add_entry,ite_and]
  split_ifs <;> push_cast <;> ring

private theorem step_entry (a : Dense n × ℕ) (e : Fin m) (x y : Fin n) :
    (matrix (G.step a e).1 x y : ℝ) = matrix a.1 x y +
      G.graph.incidence e x * (G.graph.weight e * G.graph.incidence e y) := by
  exact scatter_entry a.1 G.src[e.val] G.dst[e.val] x y G.weight[e.val]

/-- Each initially zeroed cell and each signed update costs one unit.
The counter concerns matrix writes, independently of RAM implementation. -/
def assemble : Dense n × ℕ :=
  (List.finRange m).foldl G.step (Vector.replicate _ 0,n*n)


private theorem entry (l : List (Fin m)) (a : Dense n × ℕ) (x y : Fin n) :
    (matrix (l.foldl G.step a).1 x y : ℝ) = matrix a.1 x y +
      (l.map (fun e =>
        G.graph.incidence e x * (G.graph.weight e * G.graph.incidence e y))).sum := by
  induction l generalizing a with
  | nil => simp
  | cons e l ih => rw [List.foldl_cons,ih,step_entry,List.map_cons,List.sum_cons,add_assoc]

private theorem writes (l : List (Fin m)) (a : Dense n × ℕ) :
    (l.foldl G.step a).2 = a.2 + 4*l.length := by
  induction l generalizing a with
  | nil => simp
  | cons e l ih =>
    rw [List.foldl_cons,ih,List.length_cons]
    simp only [step]
    omega

theorem assemble_spec :
    (matrix G.assemble.1).map (Rat.castHom ℝ) = G.graph.lap ∧
    G.assemble.2 = n^2 + 4*m := by
  constructor
  · ext i j
    rw [map_apply,Rat.coe_castHom,assemble,entry,Graph.lap,Matrix.mul_apply,Fin.sum_univ_def]
    simp [matrix,Matrix.diagonal_mul]
  rw [assemble,writes,List.length_finRange,sq]

end GraphAlgorithms.RationalGraph
