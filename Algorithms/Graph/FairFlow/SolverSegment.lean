import Algorithms.Matrix.Workspace.Segment
import Algorithms.Graph.FairFlow.BuildProgram

/-! Invoke the fair solver inside another algebraic RAM routine.
Both the input pages and the validated answer stay in the caller's
memory. Six registers suffice, independently of the graph size. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.COO RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I J : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I] [Fintype J]
    {G : Network V E} {C : I → Finset V} {o : Layered C J} {u v : V}
    {N B T L M r p w : ℕ} {δ c : ℝ} {s : Data real r}

structure SegmentInput (G : Network V E) (C : I → Finset V) (o : Layered C J)
    (u v : V) (N T L M : ℕ) (δ c : ℝ) (p : ℕ) (mem : ℕ → Cell) : Prop where
  header : OutputsSlice mem (p+24)
    (List.ofFn (registers (stride N) (layoutArgs G C o N T L M u δ c)))
  terminals : OutputsSlice mem (Segment.page p (stride N) 0) (keys (Balance.terminals u v))
  labels : OutputsSlice mem (Segment.page p (stride N) 1) (ownerCells C u o)
  graph : OutputsSlice mem (Segment.page p (stride N) 2) G.indexed.cells

omit [DecidableEq V] in
theorem SegmentInput.resident (dim : G.Dimensions C N)
    (size : (ownerCells C u o).length < stride N)
    (h : SegmentInput G C o u v N T L M δ c p s.mem) :
    Resident G C o u v (stride N) (Segment.input p s.mem) := by
  refine ⟨Segment.pack ?_ h.terminals,Segment.pack size h.labels,Segment.pack (graphFits dim) h.graph⟩
  rw [keys,List.length_ofFn,stride]
  omega

variable [DecidableEq E]

def segmentProgram (f : Fin 6 ↪ Fin r) : Code real r :=
  Spill.call f (.seq buildSolver checkAnswer)

theorem segment_spec (f : Fin 6 ↪ Fin r) (dim : G.Dimensions C N)
    (depth : Fintype.card J ≤ B+2) (ne : u ≠ v) (hd : 0 < δ)
    (size : (ownerCells C u o).length < stride N)
    (h : SegmentInput G C o u v N T L M δ c p s.mem)
    (room : p+Segment.space (stride N) ≤ 2^w)
    (ptr : s.regs (f 0) = .inl p) (data : s.regs (f 1) = .inl (p+88)) :
    let z := G.fairSolve C u v T L M δ
    ∃ t, ExecWithin w (segmentProgram f) s t (10*(G.buildCost C B + G.fairCost C T L M)) ∧
      t.mem (p+24+59) = .inr (if G.accepts u v c z.1 z.2 then 1 else 0) ∧
      OutputsSlice t.mem (Segment.page p (stride N) 17) (fields (COO.flatten (indicator z.1))) ∧
      OutputsSlice t.mem (Segment.page p (stride N) 19) (fields (COO.flatten z.2)) ∧
      (∀ j, j < p ∨ p+Segment.space (stride N) ≤ j → t.mem j = s.mem j) ∧
      ∀ i, (∀ j, f j ≠ i) → t.regs i = s.regs i := by
  have valid := layoutArgs_valid dim (Segment.fit _) size T L M δ c
  obtain ⟨d,build,inst,factor,_,_,_⟩ := buildSolver_spec dim depth ne
    (Segment.ready h.header valid) (Segment.header h.header) (h.resident dim size)
  obtain ⟨y,check,_,ans,bit,_⟩ := checkAnswer_spec inst ne hd factor
  have run := (build.seq check.within).mono
    (show _ ≤ G.buildCost C B + G.fairCost C T L M by rw [fairCost,outputTime]; omega)
  obtain ⟨t,go,out,keep⟩ := Spill.invoke f (by rwa [Segment.space,← Nat.add_assoc] at room)
    ptr data run
  refine ⟨t,go,?_,Segment.fields_at out ans.cutAt,Segment.fields_at out ans.flow,?_,keep⟩
  · exact (out.slots (Registers.saved 24 (n := 64) 59)).trans bit
  intro j hj
  exact out.keep j (by rwa [Segment.space,← Nat.add_assoc] at hj)

end GraphAlgorithms.Congestion.Network.Balance
