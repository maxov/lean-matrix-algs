import Algorithms.Graph.FairFlow.Parameters.Addresses
import Algorithms.Machine.Parameters.Record

/-! Compute the fair-flow schedule, precision and capacity factors
before writing the corresponding slots of the solver header. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Compiler
open MatrixAlgorithms RAMLib RAMLib.Parameters RAMLib.Algebraic Traversal Regional
variable {α : Type} {l : ℕ} {C : Context α l} {n m b : α → ℕ}
local notation "V" => (fun x => Fin (n x))
local notation "U" => (fun x => (Finset.univ : Finset (Fin (m x))))
open LevelOrder
variable {T L M r : α → ℕ} {δ c : α → ℚ}

theorem argument_code (i : ℕ) (ht : Word C T) (hl : Word C L) (hm : Word C M)
    (hd : Parameters.Field C δ) (hc : Parameters.Field C c) :
    Template C (fun x => (argument (T x) (L x) (M x) (δ x) (c x) i).compute writer) := by
  unfold argument
  split <;> first | exact .fixed _ | (simp only [Record.Entry.compute]; parameter_code; parameter_arith)

theorem header_code (ht : Word C T) (hl : Word C L) (hm : Word C M)
    (hd : Parameters.Field C δ) (hc : Parameters.Field C c) :
    Template C (fun x => writeHeader (T x) (L x) (M x) (δ x) (c x)) := by
  unfold writeHeader template
  refine .seq (.fixed _) (.seq (.fixed _) (Template.record writer _ ?_))
  intro j
  by_cases h : j.val < 32
  · simp only [h,↓reduceIte]
    exact .fixed _
  simp only [h,↓reduceIte]
  exact argument_code j.val ht hl hm hd hc

theorem adjacency_code (trim : Bool) (hr : Word C r) (hb : Word C b)
    (hc : Parameters.Field C c) :
    Template C (fun x => fromAdjacency trim (r x) (b x) (c x)) := by
  have schedule : Template C (fun x => writeArguments (b x) (c x)) := by
    simp only [writeArguments]
    apply header_code _ _ _ _ hc
    all_goals
      simp only [iterations,precision,stages,inverseLimit,capacityBits,qualityLimit]
      parameter_arith
  unfold fromAdjacency fromStream fromArcs fromPayload positionTables Regional.setup
  parameter_code

end GraphAlgorithms.Congestion.Network.Compiler
