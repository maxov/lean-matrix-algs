import Algorithms.Structures.Traversal.BucketInput
import Algorithms.Structures.Traversal.StackInput
import Algorithms.Graph.DynamicForest.PathInput
import Algorithms.Graph.Congestion.EngineSpace

/-! Build the initial machine image from singleton forest paths, two balance columns, indexed outgoing edges, and the source stack. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Extractor
open Classical DynamicForest Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib.Algebraic RAMLib.Sequence RAMLib.Algebraic.PathLookup
variable {V E : Type} {w b p h j : ℕ} {G : Network V E}
    {s t u : State} {a : Layout V} {f : E → ℝ} {F : Finset E} {D : V → V → Prop}
    {v x y : V} {i : E} {xs : List V} {es : List E} {q k : ℝ} {idx : Index V}
variable {l : LayoutData V E} {pool : Pool V E} {eng : Engine V E} {o : ℕ}
variable [Fintype V]
variable [Fintype E] {bals targets : V → ℝ}
variable {vertices : V ↪ Fin (Fintype.card V)} {edges : E ↪ Fin (Fintype.card E)}

variable [DecidableEq V]

def links (G : Network V E) (f : E → ℝ) :=
  Buckets.pointers (G.tailAt f) (G.flowStack f)

def image (G : Network V E) (l : LayoutData V E) (bals targets : V → ℝ) (f : E → ℝ)
    (j : ℕ) : ℕ ⊕ ℝ :=
  if j < l.start then PathStore.memory l.tree l.forest (fun _ => 0) (fun _ => none) j
  else if j < l.sinks then .inr (Function.extend l.supply bals (fun _ => 0) j)
  else if j < l.buckets then .inr (Function.extend l.sink targets (fun _ => 0) j)
  else if j < l.stack then
    let pool := G.pool f
    BucketTable.image l.row l.slot (tag G l pool) (magnitude pool) pool.queues (links G f) j
  else Stack.image (Machine.leaf l.tree) l.stack (balanceStack bals) j

structure Input (G : Network V E) (l : LayoutData V E) (bals targets : V → ℝ)
    (f : E → ℝ) (s : State) : Prop where
  supply : Column s l.supply Sum.inr bals
  sink : Column s l.sink Sum.inr targets
  queues : BucketTable.Holds s l.row l.slot (tag G l (G.pool f)) (magnitude (G.pool f))
    (G.pool f).queues (links G f)
  stack : Stack.Cells (Machine.leaf l.tree) s l.stack (balanceStack bals)

theorem of_image (space : Space w b l)
    (mem : ∀ j < l.scratch, s.mem j = image G l bals targets f j) :
    Input G l bals targets f s := by
  have order := space.order
  have bound := space.active
  refine ⟨?_,?_,BucketTable.of_image space.pool (Buckets.linked_group _
    (G.flowStack_unique f)) ?_,Stack.of_image ?_⟩
  · intro v
    have := space.first_range v
    rw [mem _ (by omega),image,ite_eq_right (by omega),ite_eq_left this.2]
    exact congrArg Sum.inr (l.supply_inj.extend_apply _ _ v)
  · intro v
    have := space.second_range v
    rw [mem _ (by omega),image,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left this.2]
    exact congrArg Sum.inr (l.sink_inj.extend_apply _ _ v)
  · intro j lo hi
    rw [mem j (by omega),image,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_left hi]
  intro j lo hi
  have := Finset.card_le_univ (live bals)
  rw [balanceStack_length] at hi
  rw [mem j (by omega),image,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega)]

end GraphAlgorithms.Congestion.Network.Extractor
