import Applications.Cut.Nonuniform.Solver.Binary.Round.Projection

/-! Batch all randomized scores from one flat tape. Within each row the
projection signs come first, followed by one sign per increasing radius.
Equality holds pointwise for every tape, including truncated inputs. -/
namespace SC.Solver.Round
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM MatrixAlgorithms.SDP.Binary
open scoped RatTable

def score (d : RatTable) (p : List ℚ) (l : List Bool) (start skip x : ℕ) : ℚ :=
  let r := scales d
  sumQ r.length fun k =>
    rationalSign (bit l start (skip+k)) * scaleWeight (r.getD k 0) *
      rawScore d (r.getD k 0) p x

def scores (F : RatTable) (m : ℕ) (l : List Bool) : RatTable :=
  RowTable.tabulate m F.numRows fun i x =>
    let start := width F * i
    score (squared F) (project F l start) l start F.numCols x

variable {n m : ℕ} (G : Fin n → Fin n → ℚ) (l : List Bool)

theorem score_eq (i : Fin m) (x : Fin n) :
    score (Table.table (distances (factor G).2))
      (List.ofFn fun y => rationalProj ((factor G).2 y)
        (TrialRAM.first G (Tapes.rows m (tapeLength G) l i)))
      l (tapeLength G*i.val) (factor G).1 x.val =
    fastSampler (factor G).2 (unpack G (Tapes.rows m (tapeLength G) l i)) x := by
  rw [← TrialRAM.from_tape, score, Table.table, scales_eq]
  dsimp only
  rw [List.length_ofFn, sumQ_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  have get (u : TrialRAM.Index (distances (factor G).2)) :
      (List.ofFn (Radii.atRank (distances (factor G).2))).getD u.val 0 =
        Radii.atRank (distances (factor G).2) u := by simp [List.getD_eq_getElem?_getD]
  rw [get, rawScore_eq]
  have h := bit_eq l i (Fin.natAdd (factor G).1 k)
  rw [show bit l (tapeLength G*i.val) ((factor G).1+k.val) =
      TrialRAM.second G (Tapes.rows m (tapeLength G) l i) k from h]
  rfl

theorem scores_eq (m : ℕ) :
    scores (RowTable.ofMatrix (Matrix.of (factor G).2)) m l =
      RowTable.ofMatrix (Matrix.of (fun i =>
        fastSampler (factor G).2 (unpack G (Tapes.rows m (tapeLength G) l i)))) := by
  apply MatrixAlgorithms.Rational.Binary.tabulate_ofMatrix
  intro i x
  dsimp only
  rw [width_eq, squared_eq, project_eq, RowTable.numCols_ofMatrix]
  exact score_eq G l i x

section Complexity
attribute [local irreducible] RatTable.enc encBits encRat
variable {α : Type} {e : α ↪ List Bool} {F : α → RatTable} {p : α → List ℚ}
  {w : α → List Bool} {start skip x m : α → ℕ}

@[fun_prop] theorem score_polyTime (hF : ComputableInPolyTime F e RatTable.enc)
    (hp : ComputableInPolyTime p e (encList encRat)) (hw : ComputableInPolyTime w e encBits)
    (hs : ComputableInPolyTime start e encUnary) (hk : ComputableInPolyTime skip e encUnary)
    (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun a => score (F a) (p a) (w a) (start a) (skip a) (x a)) e encRat := by
  polytime [score,sumQ]

theorem scores_polyTime (hF : ComputableInPolyTime F e RatTable.enc)
    (hm : ComputableInPolyTime m e encUnary) (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun a => scores (F a) (m a) (w a)) e RatTable.enc := by
  polytime [scores]

end Complexity
end SC.Solver.Round
