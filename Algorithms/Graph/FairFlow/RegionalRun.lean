import Algorithms.Graph.FairFlow.RegionalInput
import Algorithms.Graph.FairFlow.RegionalOutput
import Algorithms.Graph.FairFlow.RegionColumn

/-! From the four regional inputs to the validated leaf mask and
edge flow. Unused page cells and scratch registers can contain
arbitrary data from earlier solver calls. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Workspace RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Network V E} {b p w r : ℕ} {ps : List (V → V)} {U : Finset V}
    {c : Option Bool → V → ℝ} {nn : ∀ i v, v ∈ U → 0 ≤ c i v}
    {s : Data real r} {a : ℝ}
local notation "H" => reindex (mapVertices (compact G U c nn) (vertices U)) (arcs G c nn)
local notation "parts'" => numberLevels (vertices U) (parts (regionOrder U) ps)
local notation "src'" => vertices U (hub U source)
local notation "dst'" => vertices U (hub U sink)
local notation "L" => capacityBits b
local notation "Y" => inverseLimit b
local notation "T" => iterations L (qualityLimit b) Y
local notation "δ" => 1/(precision L Y : ℝ)
local notation "z" => solve G b ps c nn (regionOrder U) (vertices U) (arcs G c nn)

local notation "pitch" => rowPitch U.card (arcCount G U c nn) ps.length
local notation "answer" => candidate G b ps U c nn
local notation "ord" => Equiv.symm (Fintype.equivFin E)

theorem accept (ok : G.ComputedCall a b ps U c nn) :
    accepts H src' dst' a z.1 z.2 = true := by
  rw [accepts_iff,reindex_fair]
  have decoded := (accepts_iff ..).mp ok.1
  have good := (map_fair (vertices U)).mpr decoded
  have eq : (z.1.map (vertices U).symm.toEmbedding).map (vertices U).toEmbedding = z.1 := by
    ext
    simp
  rw [← eq]
  exact good

/-- The flow remains on the solver page in live-edge order while the cut is copied. -/
def FlowAt (G : Network V E) (U : Finset V) (c : Option Bool → V → ℝ)
    (nn : ∀ i v, v ∈ U → 0 ≤ c i v) (f : E ⊕ (Option Bool × V) → ℝ)
    (p stride : ℕ) (mem : ℕ → Cell) : Prop :=
  OutputsSlice mem (Segment.page p stride 19)
    ((edges G ord (regionOrder U) c nn).map (fun i => .inr (f i)))

omit [DecidableEq E] in
theorem FlowAt.keep {f : E ⊕ (Option Bool × V) → ℝ} {stride : ℕ} {mem after : ℕ → Cell}
    (flow : FlowAt G U c nn f p stride mem) (same : ∀ i, p ≤ i → after i = mem i) :
    FlowAt G U c nn f p stride after :=
  Record.keepSlice flow (fun i hi _ => same i (by unfold Segment.page at hi; omega))

theorem run (f : Fin 6 ↪ Fin r) (pos : 0 < b) (depth : ps.length ≤ b)
    (ok : G.ComputedCall a b ps U c nn) (h : Prepared G b ps U c nn a p s.mem)
    (room : p+Segment.space pitch ≤ 2^w)
    (ptr : s.regs (f 0) = .inl p) (data : s.regs (f 1) = .inl (p+88)) :
    ∃ t, ExecWithin w (Balance.segmentProgram f) s t (10*G.scheduledFee b ps U c a) ∧
      t.mem (p+24+59) = .inr 1 ∧
      OutputsSlice t.mem (Segment.page p pitch 17) (flags U (leaves answer.1)) ∧
      FlowAt G U c nn answer.2 p pitch t.mem ∧
      (∀ j, j < p ∨ p+Segment.space pitch ≤ j → t.mem j = s.mem j) ∧
      ∀ i, (∀ j, f j ≠ i) → t.regs i = s.regs i := by
  have le : 0 < δ := by unfold precision inverseLimit; positivity
  have size : LevelOrder.pitch (Fintype.card ↥(retained U))
      (Fintype.card ↥(live (G.attach U c nn).cap)) (parts').length = pitch := by
    rw [retained_card,Fintype.card_coe,count]
    rfl
  obtain ⟨t,go,bit,cut,flow,keep,regs⟩ := LevelOrder.packed_run (B := b) f
    (by rw [count]; omega) (by rw [count]; omega) (by simp [hub,source,sink]) le h.levels
    (by rw [size]; exact room) ptr data
  rw [size] at cut flow keep
  rw [scheduledFee,dite_eq_left nn]
  refine ⟨t,go,?_,?_,?_,keep,regs⟩
  · exact bit.trans (congrArg Sum.inr (ite_eq_left (accept ok)))
  · have e := (output G b ps U c nn).1
    have cols := congrArg (List.map (Sum.inr (α := ℕ))) e
    rw [List.map_ofFn,List.map_append,List.map_ofFn] at cols
    change OutputsSlice t.mem _ (fields (COO.flatten (Balance.indicator z.1))) at cut
    rw [show fields (COO.flatten (Balance.indicator z.1)) = _ from cols] at cut
    exact (splitCells cut).1
  have e := congrArg (List.map (Sum.inr (α := ℕ))) (output G b ps U c nn).2
  rw [List.map_ofFn,List.map_map] at e
  change OutputsSlice t.mem _ (fields (COO.flatten z.2)) at flow
  rw [show fields (COO.flatten z.2) = _ from e] at flow
  exact flow

end GraphAlgorithms.Congestion.Network.Regional
