import Algorithms.Solvers.Factorization.Theory.Action
import Algorithms.Matrix.Core.Theory.RationalVector

/-! Apply sparse edits directly to rational arrays. Prepare the transpose
and reciprocal diagonal once. The implementation and its real action both
give the zero correction at a vanishing pivot. -/
namespace MatrixAlgorithms.SparseFactor.Rational
open RationalVector
variable {n : ℕ}

noncomputable def lift (op : Edit n ℚ) : Edit n :=
  ⟨op.dst, op.src, op.weight, op.distinct⟩

def update (op : Edit n ℚ) (v : Vector ℚ n) :=
  v.set op.dst.val (v[op.dst.val] + op.weight * v[op.src.val])

def execute (ops : List (Edit n ℚ)) (v : Vector ℚ n) :=
  ops.foldl (fun x e => update e x) v

theorem update_embed (op : Edit n ℚ) (v : Vector ℚ n) :
    embed (update op v) = (lift op).apply (embed v) := by
  funext i
  by_cases same : i = op.dst
  · simp [embed,update,lift,Edit.apply,same]
  have diff : op.dst.val ≠ i.val := fun eq => same (Fin.ext eq.symm)
  simp [embed,update,lift,Edit.apply,Pi.single_eq_of_ne same,Vector.getElem_set_ne _ _ diff]

theorem execute_embed (ops : List (Edit n ℚ)) (v : Vector ℚ n) :
    embed (execute ops v) = run (ops.map lift) (embed v) := by
  induction ops generalizing v with
  | nil => rfl
  | cons e ops ih =>
    change embed (execute ops (update e v)) = _
    rw [ih,update_embed]
    rfl

theorem lift_transposed (ops : List (Edit n ℚ)) :
    (transposed ops).map lift = transposed (ops.map lift) := by
  simp only [transposed,List.map_reverse,List.map_map]
  rfl

structure Prepared (n : ℕ) where
  front : List (Edit n ℚ)
  back : List (Edit n ℚ)
  reciprocal : Vector ℚ n

def prepare (ops : List (Edit n ℚ)) (pivots : Fin n → ℚ) : Prepared n :=
  ⟨ops,transposed ops,Vector.ofFn fun i => (pivots i)⁻¹⟩

def Prepared.scale (p : Prepared n) (v : Vector ℚ n) :=
  Vector.ofFn fun i : Fin n => v[i.val] * p.reciprocal[i.val]

def Prepared.action (p : Prepared n) (v : Vector ℚ n) :=
  execute p.back (p.scale (execute p.front v))

theorem scale_embed (ops : List (Edit n ℚ)) (d : Fin n → ℚ) (v : Vector ℚ n) :
    embed ((prepare ops d).scale v) = divide (fun i => (d i:ℝ)) (embed v) := by
  funext i
  simp [embed,Prepared.scale,prepare,divide,div_eq_mul_inv]

theorem action_embed (ops : List (Edit n ℚ)) (d : Fin n → ℚ) (v : Vector ℚ n) :
    embed ((prepare ops d).action v) = action (ops.map lift) (fun i => (d i:ℝ)) (embed v) := by
  rw [Prepared.action,execute_embed,scale_embed,execute_embed]
  simp only [prepare,lift_transposed]
  rfl

end MatrixAlgorithms.SparseFactor.Rational
