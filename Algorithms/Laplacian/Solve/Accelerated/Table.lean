import Algorithms.Laplacian.Solve.Accelerated.Row
import Algorithms.Matrix.RowMajor.Array
import Algorithms.Matrix.RowMajor.Layout
import Computation.Record.Fold
import Computation.Memory.Peak

/-! Iterate over a dense table of right-hand sides in place. Three extra
registers keep the table address, number of rows and row index across each
29-register Chebyshev call. All rows share the graph and packed factor. -/
noncomputable section
namespace GraphAlgorithms.Elim.Accelerated
open MatrixAlgorithms MatrixAlgorithms.SparseFactor
open RAMLib RAMLib.Algebraic Cslib.GenericRAM Cslib.GenericRAM.Algebraic

abbrev BatchState := Data real 32
abbrev BatchCode := Code real 32
abbrev low (s : BatchState) : D := Registers.view (Registers.initial (by decide : 24 ≤ 32)) s

variable {n m r w k p q u i : ℕ} {s : BatchState} {G : Graph n m} {F : Raw n n}
    {B : Dense.Mat r n}

def applyRows (G : Graph n m) (F : Raw n n) (k : ℕ) (B : Dense.Mat r n) : Dense.Mat r n :=
  Matrix.of fun i => applyFactor G F k (B i)

private def step : BatchCode :=
  .seq (Registers.rename (Registers.initial (by decide : 29 ≤ 32)) solveRow)
    (.op (.alu .wordAdd 31 ![31,1]))

def solveRows : BatchCode := .loop (belowLength 31 30) step

structure AtRow (n k q p u r i : ℕ) (s : BatchState) : Prop where
  loc : Pointers n k q (p+3+i*n) u (low s)
  base : s.regs 29 = .inl p
  rows : s.regs 30 = .inl r
  index : s.regs 31 = .inl i

private structure Done (G : Graph n m) (F : Raw n n) (k q p u : ℕ)
    (B : Dense.Mat r n) (i : ℕ) (s t : BatchState) : Prop extends AtRow n k q p u r i t where
  solved : ∀ j : Fin r, j.val < i → Holds (low t) (p+3+j.val*n) (applyRows G F k B j)
  frame : ∀ j, (j < p+3 ∨ p+3+i*n ≤ j) → (j < u ∨ u+(1+4*n) ≤ j) → t.mem j = s.mem j

private def locations (p u r n : ℕ) :=
  Finset.Ico (p+3) (p+3+r*n) ∪ Finset.Ico u (u+(1+4*n))

private theorem next (graph : OutputsSlice s.mem 0 G.cells)
    (factor : OutputsSlice s.mem q (cells F.ops F.pivot))
    (rhs : ArrayAt s w (p+3) (Dense.flat B))
    (mat : G.cells.length ≤ p) (aux : q+(cells F.ops F.pivot).length ≤ u)
    (gap : q+(cells F.ops F.pivot).length ≤ p ∨ p+3+r*n ≤ q)
    (sep : p+3+r*n ≤ u) (room : u+1+4*n < 2^w)
    (fit : k < 2^w) (len : r < 2^w)
    {t : BatchState} (h : Done G F k q p u B i s t) (idx : i < r) :
    ∃ d, ExecWithin w step t d (rowCost n m F.ops.length k+1) ∧
      Done G F k q p u B (i+1) s d ∧ Frame Set.univ (↑(locations p u r n)) t d := by
  let j : Fin r := ⟨i,idx⟩
  have high := Nat.mul_le_mul_right n idx
  rw [Nat.succ_mul] at high
  have g := Record.keepSlice (other := t.mem) graph (fun a _ ha =>
    h.frame a (by omega) (by omega))
  have f := Record.keepSlice (other := t.mem) factor (fun a lo hi =>
    h.frame a (by omega) (by omega))
  have row : Holds (low t) (p+3+i*n) (B j) := fun a =>
    (h.frame _ (.inr (Nat.le_add_right ..)) (.inl (by omega))).trans ((Dense.rowAt rhs j).cell a)
  let core := Registers.view (Registers.initial (by decide : 29 ≤ 32)) t
  obtain ⟨e,run,pos,out,frame⟩ := solveRow_spec (s := core) h.loc g f row
    (by omega) aux (by omega) room fit
  obtain ⟨a,call,eq,save⟩ := Registers.invokeWithin (x := t) (by decide : 29 ≤ 32) run
  subst e
  have inc := exec_wordAdd (x := a) (a := 31) (b := 1) (dst := 31) (u := i) (v := 1)
    ((save _ (by decide)).trans h.index) pos.one (by omega : i+1 < 2^w)
  rw [show p+3+i*n+n = p+3+(i+1)*n by rw [Nat.succ_mul]; omega] at pos
  refine ⟨_,call.seq inc.within,
    ⟨⟨⟨⟨pos.zero,pos.one,pos.rows⟩,pos.count,pos.graph,pos.factor,pos.rhs,pos.free⟩,
      (save _ (by decide)).trans h.base,(save _ (by decide)).trans h.rows,rfl⟩,?_,?_⟩,⟨fun _ hj => (hj trivial).elim,?_⟩⟩
  · intro l hl
    by_cases same : l = j
    · subst l
      exact out
    have before : l.val < i := by have : l.val ≠ i := fun e => same (Fin.ext e); omega
    have low := Nat.mul_le_mul_right n before
    rw [Nat.succ_mul] at low
    intro v
    exact (frame _ (.inl (by omega)) (.inl (by omega))).trans (h.solved l before v)
  · intro y hy outside
    rw [Nat.succ_mul] at hy
    exact (frame y (by omega) outside).trans (h.frame y (by omega) outside)
  intro y hy
  simp only [locations,Finset.mem_coe,Finset.mem_union,Finset.mem_Ico] at hy
  exact frame y (by omega) (by omega)

/-- One transient solve is charged even partway through a row. The
space bound counts all table entries exactly once across the rows. -/
def rowsPeak (n m r z k : ℕ) := r*n+(1+4*n)+(rowCost n m z k+3)

theorem solveRows_spec (loc : AtRow n k q p u r 0 s)
    (graph : OutputsSlice s.mem 0 G.cells) (factor : OutputsSlice s.mem q (cells F.ops F.pivot))
    (table : Dense.Stored (low s) p ⟨r,n,B⟩)
    (mat : G.cells.length ≤ p) (aux : q+(cells F.ops F.pivot).length ≤ u)
    (gap : q+(cells F.ops F.pivot).length ≤ p ∨ p+3+r*n ≤ q)
    (sep : p+3+r*n ≤ u) (room : u+1+4*n < 2^w)
    (fit : k < 2^w) (len : r < 2^w) :
    ∃ t j, j ≤ r*(rowCost n m F.ops.length k+3)+2 ∧ Exec w solveRows s t j ∧
      Clock.Local w solveRows s j (rowsPeak n m r F.ops.length k) ∧
      AtRow n k q p u r r t ∧ Dense.Stored (low t) p ⟨r,n,applyRows G F k B⟩ ∧
      ∀ j, (j < p+3 ∨ p+3+r*n ≤ j) → (j < u ∨ u+(1+4*n) ≤ j) → t.mem j = s.mem j := by
  have start : Done G F k q p u B 0 s s := ⟨loc,fun _ hi => by omega,fun _ _ _ => rfl⟩
  have rhs : ArrayAt s w (p+3) (Dense.flat B) := ⟨by omega,table.data⟩
  let I (i : ℕ) := Done G F k q p u B i s
  have advance (i : ℕ) (t : BatchState) (h : I i t) (idx : i < r) :=
    next graph factor rhs mat aux gap sep room fit len h idx
  obtain ⟨t,⟨j,le,run⟩,h⟩ := scan 31 30 len I
    (fun _ _ h => ⟨h.index,h.rows⟩) start (fun i t h idx => by
      obtain ⟨d,ex,k,_⟩ := advance i t h idx
      exact ⟨d,ex,k⟩)
  obtain ⟨_,_,other,_,safe⟩ := Clock.loop (k := w) (b := belowLength 31 30) (c := step)
    (N := r) (B := rowCost n m F.ops.length k+1) (locations p u r n) I start
    (fun _ h => (belowLength_eval len le_rfl h.index h.rows).trans (by simp)) (fun i lt d inv => by
      obtain ⟨e,⟨l,cost,ex⟩,next,fr⟩ := advance i d inv lt
      exact ⟨(belowLength_eval len lt.le inv.index inv.rows).trans (by simp [lt]),
        e,l,cost,ex,next,fr⟩)
  rw [(other.unique run).2] at safe
  have peak : Clock.Local w solveRows s j (rowsPeak n m r F.ops.length k) := by
    have size : (locations p u r n).card ≤ r*n+(1+4*n) := by
      apply (Finset.card_union_le ..).trans
      simp
    intro pre post i hi y runs
    obtain ⟨W,card,fr⟩ := safe pre post i hi y runs
    exact ⟨W,by unfold rowsPeak; omega,fr⟩
  have values : ArrayAt (low t) w (p+3) (Dense.flat (applyRows G F k B)) :=
    Dense.flat_of_rows (by omega) (fun i => h.solved i i.isLt)
  exact ⟨_,j,le,run,peak,h.toAtRow,⟨(h.frame _ (by omega) (by omega)).trans table.rows,
    (h.frame _ (by omega) (by omega)).trans table.cols,
    (h.frame _ (by omega) (by omega)).trans table.len,values.cell⟩,h.frame⟩

end GraphAlgorithms.Elim.Accelerated
