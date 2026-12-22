import Algorithms.Graph.FairFlow.IncidenceRecords

/-! The three spoke columns can be scanned in the parent region.
A missing local key discards the weight even if it is nonzero. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] {G : Network V E}
    {w p q a m : ℕ} {s : D} {U : Finset V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
variable {A : Finset V} {c : Option Bool → V → ℝ}

def spokeCells (U : Finset V) (c : Option Bool → V → ℝ) (i : Option Bool) :=
  (vertexOrder U).flatMap (fun v =>
    if c i v ≠ 0 then recordCells U (spoke c (i,v)) else [])

theorem stars_records : (stars U c).flatMap (recordCells U) =
    spokeCells U c none ++ spokeCells U c source ++ spokeCells U c sink := by
  have one (i : Option Bool) (vs : List V) :
      ((((vs.map (Prod.mk i)).filter (fun x => decide (c x.1 x.2 ≠ 0))).map (spoke c)).flatMap
        (recordCells U)) =
       vs.flatMap (fun v => if c i v ≠ 0 then recordCells U (spoke c (i,v)) else []) := by
    induction vs with
    | nil => rfl
    | cons v vs ih => by_cases z : c i v = 0 <;> simpa [z] using ih
  simp only [stars,spokeKeys,hubs,SProd.sprod,List.product,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.filter_append,List.map_append,List.flatMap_append,one,spokeCells,
    List.append_assoc]

def liveSpoke (U : Finset V) (i : Option Bool) (f : V → ℝ) (v : V) :=
  COO.Stream.liveEntry N (U.card+(hubIndex i).val) (lookupKey U v) (f v)

theorem spoke_records (sub : U ⊆ A) (i : Option Bool) {f : V → ℝ}
    (eq : ∀ v ∈ U, f v = c i v) :
    (List.finRange (Fintype.card ↥A)).flatMap (fun j => liveSpoke U i f (regionOrder A j)) =
      spokeCells U c i := by
  have ids := region_list A
  rw [leafList,List.ofFn_eq_map] at ids
  rw [← List.flatMap_map (fun j => (regionOrder A j).val) (liveSpoke U i f),ids,
    spokeCells,← vertexOrder_filter sub]
  induction vertexOrder A with
  | nil => rfl
  | cons v vs ih =>
    by_cases hv : v ∈ U
    · have lt := (localIndex_lt hv).trans_le (card_le_univ _)
      by_cases z : c i v = 0 <;>
        simpa [liveSpoke,lookupKey,COO.Stream.liveEntry,hv,lt,eq v hv,z,recordCells,spoke,
          COO.Stream.entry,address] using ih
    simpa [liveSpoke,lookupKey,COO.Stream.liveEntry,hv] using ih

end GraphAlgorithms.Congestion.Network.Regional
