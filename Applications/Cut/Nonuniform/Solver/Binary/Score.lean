import Applications.Cut.Nonuniform.Solver.Binary.Mesh

/-! Price each interval once in total, splitting a tied interval among
its entering vertices. Every scan visits at most the number of vertices. -/
namespace SC.Solver
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM MatrixAlgorithms.SDP.Binary
open scoped RatTable

namespace Grid
open Compressed
def summary (k X : ℕ → ℚ) (m : ℚ) (i n : ℕ) : Stats :=
  let front := ((List.range n).filter fun j => decide (k i < k j)).map k
  let past := ((List.range n).filter fun j => decide (k j ≤ k i)).map X
  let ties := ((List.range n).map fun j => if k j = k i then (1:ℚ) else 0).sum
  ⟨smallest front m,largest past (X i),smallest past (X i),ties⟩

theorem step (k X : ℕ → ℚ) (m : ℚ) (i n : ℕ) :
    summary k X m i (n+1) =
      includeVertex (summary k X m i n) (k i) (k n) (X n) := by
  rcases lt_trichotomy (k i) (k n) with lt|eq|gt
  · simp [summary,List.range_succ,lt,lt.not_ge,lt.ne',smallest,largest,includeVertex,min_comm]
  · simp [summary,List.range_succ,eq,smallest,largest,includeVertex,min_comm,max_comm]
  · simp [summary,List.range_succ,gt,gt.le,gt.not_gt,gt.ne,smallest,largest,includeVertex,
      min_comm,max_comm]

variable {n : ℕ} {k X : ℕ → ℚ} {K : Fin n → ℕ} {v : Fin n → ℚ}

theorem summary_eq (m : ℕ) (hk : ∀ j : Fin n, k j.val = K j)
    (hv : ∀ j : Fin n, X j.val = v j) (i : Fin n) (l : ℕ) (hl : l ≤ n) :
    summary k X m i.val l = stats K m v i (seen n l) := by
  induction l with
  | zero => rw [init]; simp [summary,smallest,largest,hv]
  | succ l ih =>
    rw [step,ih (by omega),hk i,hk ⟨l,hl⟩,hv ⟨l,hl⟩]
    exact (Compressed.add K m v i ⟨l,hl⟩).symm

def one (W : RatTable) (r m : ℚ) (f : List ℚ) (x i : ℕ) : ℚ :=
  let k := index W r m x
  let v := mean W r f
  term (summary k v m i W.numRows) m (k i)

theorem one_eq (d : Fin n → Fin n → ℚ) (r : ℚ) (m : ℕ) (f : Fin n → ℚ) (x i : Fin n) :
    one (Table.table d) r m (List.ofFn f) x.val i.val =
      price (fastIndex d x r m) m (fun z => rationalMean (fastInner d z r) f) i := by
  unfold one
  dsimp only
  rw [show (Table.table d).numRows = n from rfl,
    summary_eq m (index_eq d r m x) (mean_eq d r f) i n le_rfl,index_eq,done]

end Grid

def rawScore (d : RatTable) (r : ℚ) (f : List ℚ) (x : ℕ) : ℚ :=
  sumQ d.numRows (Grid.one d r (Grid.length d r) f x)

theorem rawScore_eq {n : ℕ} (d : Fin n → Fin n → ℚ) (r : ℚ) (f : Fin n → ℚ) (x : Fin n) :
    rawScore (RowTable.ofMatrix (Matrix.of d)) r (List.ofFn f) x.val =
      fastScore d r (mesh d r) f x := by
  change rawScore (Table.table d) r _ x.val = _
  rw [rawScore, Grid.length_eq,show (Table.table d).numRows = n from rfl,
    sumQ_eq,←Compressed.fast]
  exact Finset.sum_congr rfl fun i _ => Grid.one_eq d r _ f x i

attribute [local irreducible] RatTable.enc encRat
variable {α : Type} {e : α ↪ List Bool} {d : α → RatTable}
  {r m : α → ℚ} {f : α → List ℚ} {x i : α → ℕ}

@[fun_prop] theorem Grid.one_polyTime (hd : ComputableInPolyTime d e RatTable.enc)
    (hr : ComputableInPolyTime r e encRat) (hm : ComputableInPolyTime m e encRat)
    (hf : ComputableInPolyTime f e (encList encRat)) (hx : ComputableInPolyTime x e encUnary)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun a => Grid.one (d a) (r a) (m a) (f a) (x a) (i a)) e encRat := by
  polytime [Grid.one,Grid.summary,Compressed.term]

@[fun_prop] theorem rawScore_polyTime (hd : ComputableInPolyTime d e RatTable.enc)
    (hr : ComputableInPolyTime r e encRat) (hf : ComputableInPolyTime f e (encList encRat))
    (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun a => rawScore (d a) (r a) (f a) (x a)) e encRat := by
  polytime [rawScore,sumQ]

end SC.Solver
