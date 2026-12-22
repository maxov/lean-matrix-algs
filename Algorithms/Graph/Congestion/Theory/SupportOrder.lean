import Algorithms.Graph.Congestion.Theory.Peel
import Algorithms.Graph.Congestion.Theory.SourceOrder
import Algorithms.Graph.Congestion.Theory.RegionOrder

/-! Populate stacks by scanning the input forward. The last record
read becomes the first one extracted. Restriction to a region skips
only records that are zero in the corresponding global vector. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    (G : Network V E) (d : V → ℝ) (f : E → ℝ) {A : Finset V}
local notation "ord" => Equiv.symm (Fintype.equivFin E)

def balanceStack (d : V → ℝ) := (vertexOrder (live d)).reverse

theorem balanceStack_unique : (balanceStack d).Nodup :=
  List.nodup_reverse.mpr ((vertexOrder_perm _).nodup_iff.mpr (nodup_toList _))

@[simp] theorem mem_balanceStack (x : V) : x ∈ balanceStack d ↔ d x ≠ 0 := by
  rw [balanceStack,List.mem_reverse,(vertexOrder_perm _).mem_iff,mem_toList,mem_live]

theorem balanceStack_length : (balanceStack d).length = (live d).card := by
  rw [balanceStack,List.length_reverse,(vertexOrder_perm _).length_eq,length_toList]

theorem balanceStack_local (sub : live d ⊆ A) :
    (balanceStack d).reverse = (vertexOrder A).filter (fun v => decide (d v ≠ 0)) := by
  simp [balanceStack,← vertexOrder_filter sub]

def flowStack (G : Network V E) (f : E → ℝ) :=
  ((G.sourceScan (Fintype.equivFin E).symm (vertexOrder univ)).filter
    (fun i => decide (f i ≠ 0))).reverse

theorem flowStack_unique : (G.flowStack f).Nodup :=
  List.nodup_reverse.mpr (List.Nodup.filter _ (G.sourceScan_unique ord
    ((vertexOrder_perm _).nodup_iff.mpr (nodup_toList _))))

@[simp] theorem mem_flowStack (e : E) : e ∈ G.flowStack f ↔ f e ≠ 0 := by
  simp [flowStack,mem_sourceScan,(vertexOrder_perm _).mem_iff]

theorem flowStack_length : (G.flowStack f).length = (live f).card := by
  classical
  have perm : (G.flowStack f).Perm (live f).toList :=
    (List.perm_ext_iff_of_nodup (G.flowStack_unique f) (nodup_toList _)).mpr (by simp)
  rw [perm.length_eq,length_toList]

theorem flowStack_zero : G.flowStack 0 = [] :=
  List.eq_nil_iff_forall_not_mem.mpr (by simp)

theorem flowStack_local (sub : ∀ e, f e ≠ 0 → G.src e ∈ A) :
    (G.flowStack f).reverse = (G.sourceScan ord (vertexOrder A)).filter
      (fun e => decide (f e ≠ 0)) := by
  rw [flowStack,List.reverse_reverse,G.sourceScan_filter _ _ A _
    (fun e h => sub e (of_decide_eq_true h)),vertexOrder_filter (subset_univ _)]

end GraphAlgorithms.Congestion.Network
