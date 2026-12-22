import Algorithms.Graph.FairFlow.BalanceRows
import Algorithms.Graph.FairFlow.FlowStep

/-! Align the prefix of the solver's flow column with the ordinary
edge triples. Addresses of both endpoints index the same cut column. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] {A W L C : Finset V}
    {w p q z r lo hi : ℕ} {s : D} {d : V → ℝ}
local notation "N" => Fintype.card V
local notation "base" => leafBase N (pathWidth V)
variable [Fintype E] {G : Network V E} {y : E → ℝ} {u : ℝ}
local notation "nodes" => nodeBase N (pathWidth V)
local notation "keys" => ordinaryKeys G A
local notation "count" => List.length (ordinaryKeys G A)

def scaledFlow (G : Network V E) (A C : Finset V) (y : E → ℝ) (u : ℝ) (e : E) :=
  u*(G.induced A).restrictFlow (A \ C) y e

omit [Fintype E] [Fintype V] in
theorem scaledFlow_eq {e : E} (left : G.src e ∈ A) (right : G.dst e ∈ A) :
    flowValue (y e) (if G.src e ∈ C then 1 else 0) (if G.dst e ∈ C then 1 else 0) u =
      scaledFlow G A C y u e := by
  by_cases src : G.src e ∈ C <;> by_cases dst : G.dst e ∈ C <;>
    simp [flowValue,scaledFlow,restrictFlow,induced,left,right,src,dst]

theorem flag_cell {mem : ℕ → ℕ ⊕ ℝ} (h : OutputsSlice mem q (flags A C)) {v : V} (hv : v ∈ A) :
    mem (q+localIndex A v) = .inr (if v ∈ C then 1 else 0) := by
  let i := (regionOrder A).symm ⟨v,hv⟩
  have eq := h i.val (by rw [flags,Traversal.column_length]; simpa using i.isLt)
  simp only [flags,Traversal.column,List.getElem_ofFn] at eq
  simpa [i,localIndex,hv] using eq

theorem ordinary_fields {mem : ℕ → ℕ ⊕ ℝ}
    (h : OutputsSlice mem r ((ordinary G A).flatMap (recordCells A))) (i : Fin count) :
    mem (r+3*i.val) = .inl (localIndex A (G.src ((keys).get i))) ∧
    mem (r+3*i.val+1) = .inl (localIndex A (G.dst ((keys).get i))) := by
  rw [ordinary,List.flatMap_map] at h
  exact ⟨Algebraic.Record.fieldAt h (d := 3) (fun _ _ => rfl) i (j := 0) (by decide) rfl,
    Algebraic.Record.fieldAt h (d := 3) (fun _ _ => rfl) i (j := 1) (by decide) rfl⟩

structure FlowColumns (G : Network V E) (A C : Finset V) (y : E → ℝ) (u : ℝ) (p q r : ℕ)
    (s : D) : Prop where
  one : s.regs 1 = .inl 1
  len : s.regs 2 = .inl (ordinaryKeys G A).length
  arcs : s.regs 5 = .inl r
  cut : s.regs 6 = .inl q
  flow : s.regs 7 = .inl p
  unit : s.regs 8 = .inr 1
  start : s.regs 9 = .inl base
  stride : s.regs 10 = .inl 2
  zero : s.regs 11 = .inr 0
  node : s.regs 17 = .inl nodes
  three : s.regs 18 = .inl 3
  scale : s.regs 20 = .inr u
  signed : OutputsSlice s.mem p ((ordinaryKeys G A).map (fun e => .inr (y e)))
  removed : OutputsSlice s.mem q (flags A C)
  data : OutputsSlice s.mem r ((ordinary G A).flatMap (recordCells A))

theorem ordinary_length :
    ((ordinary G A).flatMap (recordCells A)).length = 3*count := by
  rw [Algebraic.Record.cells_length _ (n := 3) (fun _ => rfl),ordinary,List.length_map,Nat.mul_comm]

end GraphAlgorithms.Congestion.Network.Regional
