import Algorithms.Laplacian.Resistance.Batch
import Algorithms.Laplacian.Resistance.Scores
import Algorithms.Laplacian.Resistance.Theory.Driver
import Algorithms.Laplacian.Solve.Accelerated.Live

/-! In-place solution of the signed demands followed by a score sweep.
The normalized graph and the original weight scale remain at the front of
memory. The table may start anywhere beyond those cells. The score vector
is written immediately after the table once all solves are complete. -/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance
open MatrixAlgorithms MatrixAlgorithms.SparseFactor
open Elim Elim.Accelerated RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m r w p q u Y : ℕ} {G : Graph n m} {s : BatchState} {ε : ℝ}
    {F : Raw n n} {z : Store (n+1)} {σ : Fin r → Fin m → Bool}

def scaledInput (G : Graph n m) := Edges.unitEnc.encode (⟨n,m,G.inUnits⟩,G.unitWeight)

theorem scaled_cells (h : OutputsSlice s.mem 0 (scaledInput G)) :
    OutputsSlice s.mem 0 G.inUnits.cells := by
  obtain ⟨graph,_⟩ := splitCells (l := Edges.graphEnc.encode ⟨n,m,G.inUnits⟩)
    (t := [Sum.inr (α := ℕ) G.unitWeight]) h
  exact (splitCells (l := G.inUnits.cells) (t := [.inl n]) graph).1

def potentials (G : Graph n m) (z : Store (n+1)) (Y : ℕ) (ε : ℝ)
    (σ : Fin r → Fin m → Bool) : Dense.Mat r n := Matrix.of (table G z Y ε σ)

def weights (G : Graph n m) (A : Dense.Mat r n) : Vec m :=
  fun e => G.inUnits.weight e * estimate A (G.src e) (G.dst e)

structure Solved (G : Graph n m) (A : Dense.Mat r n) (p : ℕ) (s : BatchState) : Prop where
  zero : s.regs 0 = .inl 0
  base : s.regs 23 = .inl p
  scaled : OutputsSlice s.mem 0 (scaledInput G)
  values : Dense.Stored (low s) p ⟨r,n,A⟩

theorem solve_spec (rep : Incidence.Machine.Represents z F)
    (call : Call (bits m Y) p q u s) (scaled : OutputsSlice s.mem 0 (scaledInput G))
    (factor : OutputsSlice s.mem q (Operator.cellsEnc.encode (SparseFactor.cells F.ops F.pivot)))
    (rhs : Dense.Stored (low s) p (batchResult G ε σ)) (gap : COO.width m+1 ≤ p)
    (space : Room n m r (bits m Y) p q u w F.ops.length) :
    ∃ t, ExecWithin w live s t (tableCost n m r z.draws (bits m Y)) ∧
      Solved G (potentials G z Y ε σ) p t ∧
      ∀ j, (j < p+3 ∨ p+3+r*n ≤ j) → (j < u ∨ u+(1+4*n) ≤ j) → t.mem j = s.mem j := by
  obtain ⟨t,run,zero,ptr,values,frame⟩ := live_represented (B := demands G ε σ)
    rep call (scaled_cells (s := s) scaled) factor rhs space
  refine ⟨_,run,⟨zero,ptr,Record.keepSlice scaled ?_,values⟩,frame⟩
  intro j _ hj
  rw [scaledInput,unit_length] at hj
  have := space.table
  exact frame j (by omega) (by omega)

def collectScores : BatchCode := Registers.rename (Registers.initial (by decide : 24 ≤ 32)) scores

structure Scored (G : Graph n m) (A : Dense.Mat r n) (a w : ℕ) (s : BatchState) : Prop where
  zero : s.regs 0 = .inl 0
  base : s.regs 20 = .inl a
  scaled : OutputsSlice s.mem 0 (scaledInput G)
  values : slice 20 vectorEnc w (List.ofFn (weights G A)) (low s)

theorem collectScores_spec {A : Dense.Mat r n} (h : Solved G A p s)
    (hn : n < 2^w) (hr : r < 2^w) (gap : COO.width m+1 ≤ p) (room : p+3+r*n+1+m < 2^w) :
    ∃ t, ExecWithin w collectScores s t (m*(12*r+21)+23) ∧ Scored G A (p+3+r*n) w t ∧
      ∀ j, (j < p+3+r*n ∨ p+3+r*n+(m+1) ≤ j) → t.mem j = s.mem j := by
  obtain ⟨d,run,writes,out,ptr⟩ := scores_spec (s := low s) (Y := A) h.zero h.base
    (scaled_cells (s := s) h.scaled) h.values hn hr (by unfold COO.width at gap; omega) room
  obtain ⟨t,invoke,eq,_⟩ := Registers.invokeWithin (x := s) (by decide : 24 ≤ 32) run
  subst d
  have frame (j) (hj : j < p+3+r*n ∨ p+3+r*n+(m+1) ≤ j) : t.mem j = s.mem j :=
    (WritesIn.frame writes run).mem j (by simp only [Set.mem_Ico]; omega)
  refine ⟨_,invoke,⟨(Frame.saved run 0 (by decide)).trans h.zero,ptr,
    Record.keepSlice h.scaled ?_,out⟩,frame⟩
  intro j _ hj
  rw [scaledInput,unit_length] at hj
  exact frame j (by omega)

def solveScores : BatchCode := .seq live collectScores

def solveScoresCost (n m r z Y : ℕ) := tableCost n m r z (bits m Y) + (m*(12*r+21)+23)

/-- An external tape is safe in any gap disjoint from the table entries,
the score vector and the trailing workspace. In particular it can precede
the table or follow the entire allocation. -/
theorem solveScores_spec (rep : Incidence.Machine.Represents z F)
    (call : Call (bits m Y) p q u s) (scaled : OutputsSlice s.mem 0 (scaledInput G))
    (factor : OutputsSlice s.mem q (Operator.cellsEnc.encode (SparseFactor.cells F.ops F.pivot)))
    (rhs : Dense.Stored (low s) p (batchResult G ε σ)) (gap : COO.width m+1 ≤ p)
    (space : Room n m r (bits m Y) p q u w F.ops.length) (room : p+3+r*n+1+m < 2^w) :
    ∃ t, ExecWithin w solveScores s t (solveScoresCost n m r z.draws Y) ∧
      Scored G (potentials G z Y ε σ) (p+3+r*n) w t ∧
      ∀ j, (j < p+3 ∨ p+3+r*n+(m+1) ≤ j) → (j < u ∨ u+(1+4*n) ≤ j) → t.mem j = s.mem j := by
  obtain ⟨a,run,h,frame⟩ := solve_spec rep call scaled factor rhs gap space
  obtain ⟨t,read,result,rest⟩ := collectScores_spec h (by have := space.space; omega) space.rows gap room
  exact ⟨_,run.seq read,result,fun j hj hu => (rest j (by omega)).trans (frame j (by omega) hu)⟩

end GraphAlgorithms.Graph.Resistance
