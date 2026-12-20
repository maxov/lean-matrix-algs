import GraphAlgorithms.SchurPacked
import GraphAlgorithms.Banked.SchurEmit

/-! The reference builder uses two row-major matrices for exact fill.
It pays for a full matrix pass at each pivot. -/
namespace RealRAM.Schur.RAM
noncomputable section
open GraphAlgorithms.Schur
open MatrixAlgorithms.SparseFactor
variable {n m p : ℕ} {s t : Memory} {A : Mat n} {ops : List (Edit n)}
  {G : Graph n m} {d b : Vec n}

def row : NatExpr 2 true := NatExpr.quot idx (header 0)
def col : NatExpr 2 true := NatExpr.rem idx (header 0)
def size : NatExpr 1 true := NatExpr.mul (header 0) (header 0)
def delta (a : NatExpr 2 true) := ScalarExpr.cast (.sub (.lit 1)
  (.add (.sub a pivot) (.sub pivot a)))

def updateExpr := ScalarExpr.add
  (.sub (.load 1 idx) (.mul (.div (entry row pivot) (entry pivot pivot)) (entry pivot col)))
  (.mul (.mul (delta row) (delta col)) (entry pivot pivot))

theorem delta_spec (l : Fin (n*n)) (k i : Fin n) (a : NatExpr 2 true)
    (ha : a.read (RealRAM.push l.val (RealRAM.push k.val emptyEnv)) t = i.val) :
    (delta a).read (RealRAM.push l.val (RealRAM.push k.val emptyEnv)) t = if i = k then 1 else 0 := by
  change ((1 - (a.read (RealRAM.push l.val (RealRAM.push k.val emptyEnv)) t - k.val + (k.val - a.read (RealRAM.push l.val (RealRAM.push k.val emptyEnv)) t)) : ℕ) : ℝ) = _
  rw [ha]
  by_cases eq : i = k
  · simp [eq]
  have ne := mt Fin.ext eq
  rw [ite_eq_right eq,show 1 - (i.val - k.val + (k.val - i.val)) = 0 by omega]
  simp

theorem update_spec (h : Network A) (k : Fin n) (hn : s.nat 0 0 = n)
    (hx : Holds 1 (Dense.flat A) s) :
    Hoare (tabulate size 6 updateExpr) (· = s)
      (fun t => ScalarFrame 6 s t ∧ Holds 6 (Dense.flat (separate A k)) t)
      (tabCost size (n*n) updateExpr) (RealRAM.push k.val emptyEnv) := by
  refine tabulate_spec (RealRAM.push k.val emptyEnv) s size 6 updateExpr _ (congrArg₂ (· * ·) hn hn) ?_
  intro l t f _
  have x := f.keep (by decide) hx
  have nt : t.nat 0 0 = n := by rw [f.nat,hn]
  have r := delta_spec (t := t) l k l.divNat row (by
    change l.val / t.nat 0 0 = l.val / n; rw [nt])
  have c := delta_spec (t := t) l k l.modNat col (by
    change l.val % t.nat 0 0 = l.val % n; rw [nt])
  have colK : (entry row pivot).read (RealRAM.push l.val (RealRAM.push k.val emptyEnv)) t = A l.divNat k := by
    change t.scalar 1 (k.val + t.nat 0 0 * (l.val / t.nat 0 0)) = _
    rw [nt]; exact Dense.cell x l.divNat k
  have rowK : (entry pivot col).read (RealRAM.push l.val (RealRAM.push k.val emptyEnv)) t = A k l.modNat := by
    change t.scalar 1 (l.val % t.nat 0 0 + t.nat 0 0 * k.val) = _
    rw [nt]; exact Dense.cell x k l.modNat
  have diag : (entry pivot pivot).read (RealRAM.push l.val (RealRAM.push k.val emptyEnv)) t = A k k := by
    change t.scalar 1 (k.val + t.nat 0 0 * k.val) = _
    rw [nt]; exact Dense.cell x _ _
  simp only [updateExpr,ScalarExpr.read,colK,rowK,diag,r,c]
  change t.scalar 1 l - _ + _ = _
  rw [x l]
  change schur A k l.divNat l.modNat + _ = separate A k l.divNat l.modNat
  by_cases eq : l.divNat = k
  · simp [eq,schur_zero h,separate]
  simp [eq,separate]

def update := tabulate size 6 updateExpr ;; tabulate size 1 (.load 6 idx)
def updateTime (n : ℕ) := tabCost size (n*n) updateExpr + (6 + n*n*6)

theorem matrix_spec (h : Network A) (k : Fin n) :
    Hoare update (Data G d b p A ops) (Data G d b p (separate A k) ops)
      (updateTime n) (RealRAM.push k.val emptyEnv) := by
  apply liftHoare
  intro s hs
  apply (update_spec h k hs.input.graph.vertices hs.mat).bind
  rintro u ⟨f,mat⟩
  have hu := hs.input.keep f (by decide)
  have hn := hu.graph.vertices
  apply (tabulate_spec (RealRAM.push k.val emptyEnv) u size 1 (.load 6 idx) (Dense.flat (separate A k))
    (congrArg₂ (· * ·) hn hn) (fun i _ g _ => g.keep (by decide) mat i)).post
  rintro t ⟨g,out⟩
  exact ⟨hu.keep g (by decide), by rw [g.nat,f.nat,hs.precision],out,
    (hs.table.keep f (by decide)).keep g (by decide)⟩

def stage := column ;; update
def stageTime (n : ℕ) := (3 + n*46) + updateTime n

theorem stage_spec (h : Network A) (k : Fin n) :
    Hoare stage (Data G d b p A ops)
      (Data G d b p (separate A k) (ops ++ edits A k)) (stageTime n) (RealRAM.push k.val emptyEnv) :=
  (column_spec h k).seq (matrix_spec h k)

def stages := Code.forRange (header 0) stage
def stagesTime (n : ℕ) := 3 + n * (stageTime n + 2)

theorem all_spec (h : Network A) :
    Hoare stages (Data G d b p A [])
      (Data G d b p (build A (order n)).mat (build A (order n)).ops) (stagesTime n) := by
  let I := fun i => Data G d b p (build A ((order n).take i)).mat (build A ((order n).take i)).ops
  suffices t : Hoare stages (Data G d b p A []) (I n) (stagesTime n) by
    simpa only [I,order,List.take_of_length_le (List.length_finRange (n := n)).le] using t
  apply Hoare.loop_const (header 0) n I (stageTime n)
  · intro s hs
    exact ⟨hs.input.graph.vertices, hs⟩
  intro i hi
  have hl : i < (List.finRange n).length := by simpa using hi
  simp only [I,order,List.take_succ_eq_append_getElem hl,build_append,List.getElem_finRange]
  exact stage_spec (build_network h _) (⟨i,hi⟩ : Fin n)

end
end RealRAM.Schur.RAM
