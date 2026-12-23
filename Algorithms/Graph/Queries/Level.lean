import Algorithms.Matrix.Vector.Cells
import Algorithms.Graph.FairFlow.Boundaries
import Algorithms.Graph.Congestion.Refinement
import Algorithms.Matrix.Vector.ZipAt
import Algorithms.Matrix.Indexed.GatherZip

/-! A level is stored as two columns. The hierarchy already contains
the owner of each vertex. The second column scales the sums for each
owner, including owners of empty or closed blocks. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Queries
open MatrixAlgorithms Kernel Indexed RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (G : Network V E) (P : V → V)
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V

def multiplier (c : ℝ) := if c = 0 then 1 else c⁻¹
def scaleOf (v : V) := multiplier (G.cut (block P v))
def weights := COO.flatten (scaleOf G P)

def factors (ps : List (V → V)) := ps.flatMap fun p => fieldCells (weights G p)
def owners (ps : List (V → V)) := ps.flatMap (Refinement.row enumV)

@[simp] theorem factors_length (ps : List (V → V)) :
    (factors G ps).length = ps.length*N := by
  induction ps <;> simp_all [factors,Nat.add_mul,add_comm]

omit [DecidableEq V] in
@[simp] theorem owners_length (ps : List (V → V)) :
    (owners ps).length = ps.length*N := by
  induction ps <;> simp_all [owners,Refinement.row_length,Nat.add_mul,add_comm]

/-- Guarded division already reports a zero denominator. Add that bit
to the reciprocal to preserve signed imbalance on a closed block. -/
def invert : Block :=
  .seq (.op (.const 8 (.rational 1))) <| .seq (checkedDiv 8 9 10) (.op (.alu .add 8 ![8,10]))

theorem invert_spec : Binary invert (fun _ c => multiplier c) 6 := by
  refine ⟨rfl,?_⟩
  intro w s x c _ hc
  obtain ⟨t,run,val,flag,_⟩ := checkedDiv_spec (s := s.set 8 (.inr 1)) (a := 8) (b := 9)
    (flag := 10) (x := 1) w rfl hc (by decide) (by decide)
  have go : Exec w invert s _ 6 := exec_one.seq (run.seq (exec_add (dst := 8) val flag))
  exact ⟨_,go,by simp [Data.set,multiplier]; split <;> simp_all,Frame.scratch go.within _ (by rfl)⟩

def keys := some ∘ labels enumV P

theorem cuts : (fun i => Boundary.update G.endpoints 0 (keys P) (some i)) =
    COO.flatten (fun v => G.cut (block P v)) := by
  funext j
  obtain ⟨v,rfl⟩ := (enumV).surjective j
  rw [Boundary.update_eq,COO.flatten_at,endpoints,List.map_ofFn,List.sum_ofFn,cut,
    ← (Fintype.equivFin E).sum_comp]
  simp only [Pi.zero_apply,zero_add]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [keys,Function.comp_apply,labels,Equiv.symm_apply_apply,COO.Layered.charge_eq,
    Option.some.injEq,Equiv.apply_eq_iff_eq,cross,mem_block]
  by_cases hs : P (G.src e) = v <;> by_cases ht : P (G.dst e) = v <;> simp [hs,ht]

variable {w n p q : ℕ} {s : D}

theorem readFields {x : Vec n} (data : OutputsSlice s.mem p (fieldCells x)) : Holds s p x := by
  intro i
  simpa [fieldCells] using data i.val (by simp)

end GraphAlgorithms.Congestion.Network.Queries
