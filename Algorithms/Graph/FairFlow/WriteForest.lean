import Algorithms.Graph.FairFlow.ForestBounds
import Algorithms.Graph.FairFlow.WriteBalances

/-! Write signed arcs and both balance streams consecutively. Only
the output interval is modified. The three cursors are physical. -/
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
variable [DecidableEq E] {j o : ℕ}
open Extractor
local notation "M" => Fintype.card E
local notation "W₀" => Extractor.width V E
local notation "L₁" => forestLayout G A
local notation "f" => scaledFlow G A C y u
local notation "supply" => leftMass (W \ C) L d
local notation "target" => masked ((W \ C) \ L) d
local notation "data" => recordsIn (G.induced A) L₁ supply target f
local notation "start" => o+65+LayoutData.scratch L₁+17
local notation "arcs" => edgeData (G.induced A) L₁ f
local notation "balances" => balanceData L₁ target ++ balanceData L₁ supply

def writeForest : Block := .seq flowRows (.seq switchToBalances writeBalances)

theorem writeForest_spec (h : FlowColumns G A C y u p (z+N) r s)
    (sub : W ⊆ A) (support : live f ⊆ live (G.induced A).cap)
    (cur : s.regs 4 = .inl start) (n : s.regs 21 = .inl A.card)
    (size : s.regs 23 = .inl N) (side : s.regs 22 = .inl (j+A.card+roundRegs.length))
    (active : OutputsSlice s.mem z (flags A W)) (weight : OutputsSlice s.mem j (Traversal.column A d))
    (split : OutputsSlice s.mem (j+A.card+roundRegs.length) (flags A L))
    (early : z+N+A.card ≤ j) (low : j+A.card+roundRegs.length+A.card ≤ o)
    (flow : p+count ≤ o) (pairs : r+3*count ≤ o)
    (room : o+65+2^W₀ < 2^w) :
    ∃ t, ExecWithin w writeForest s t (35*count+52*A.card+16) ∧
      Written (G.induced A) L₁ supply target f (o+65) t ∧
      (∀ i ∈ ([0,1,22] : List Reg), t.regs i = s.regs i) ∧
      ∀ i, i < o ∨ o+65+2^W₀ ≤ i → t.mem i = s.mem i := by
  obtain ⟨len,baseFit,slots⟩ := forest_bounds (G := G) (A := A) (W := W) (C := C)
    (L := L) (d := d) (y := y) (u := u) room
  have eq : data = arcs ++ (balances) := rfl
  rw [eq,List.length_append,← Nat.add_assoc] at len
  have wide : 3 < 2^w := by omega
  have edges := flowRows_spec (q := z+N) (lo := o) (hi := o+65+2^W₀) support flow (by omega) pairs
    room (by omega) wide baseFit slots
  obtain ⟨v,go,fixed,ptr,head,fr⟩ := edges start s (by omega) (by omega) h cur
  have saved := Frame.saved go
  obtain ⟨e,move,last,num,mask,addr,mem⟩ := switchToBalances_spec (z := z) (p := j) (A := A)
    ((saved 21 rfl).trans n) ((saved 23 rfl).trans size) fixed.cut ((saved 22 rfl).trans side)
    ptr (by omega) (by omega) (by omega : start+(arcs).length < 2^w)
  have stay := Frame.saved move
  have cols : BalanceColumns A W C L d j (z+N) z (j+A.card+roundRegs.length) e := by
    refine ⟨(stay 1 rfl).trans fixed.one,num,mask,(stay 6 rfl).trans fixed.cut,addr,
      (stay 8 rfl).trans fixed.unit,(stay 9 rfl).trans fixed.start,(stay 10 rfl).trans fixed.stride,
      (stay 11 rfl).trans fixed.zero,(stay 22 rfl).trans ((saved 22 rfl).trans side),?_,?_,?_,?_⟩
    all_goals rw [mem]
    · apply Algebraic.Record.keepSlice weight
      intro i _ hi
      rw [Traversal.column_length] at hi
      exact fr i (by omega)
    · apply Algebraic.Record.keepSlice active
      intro i _ hi
      rw [flags,Traversal.column_length] at hi
      exact fr i (by omega)
    · exact fixed.removed
    apply Algebraic.Record.keepSlice split
    intro i _ hi
    rw [flags,Traversal.column_length] at hi
    exact fr i (by omega)
  obtain ⟨t,run,stop,fin,out,keep⟩ := writeBalances_spec (G := G) (lo := o) cols
    ((stay 4 rfl).trans ptr) sub (by omega) (by omega) low (by omega)
    (by omega) (len.trans room) (by omega) baseFit
  have all := go.seq (move.seq run)
  have first : OutputsSlice t.mem start arcs :=
    Algebraic.Record.keepSlice head (fun i _ hi => (keep i (.inl hi)).trans (congrFun mem i))
  refine ⟨t,all.mono ?_,⟨?_,?_,?_,joinSlices first out⟩,?_,?_⟩
  · omega
  · exact ((Frame.saved run 20 rfl).trans last).trans (congrArg Sum.inl (by
      change start+(arcs).length = o+65+((L₁).scratch+17+(arcs).length); omega))
  · exact stop.trans (congrArg Sum.inl (by
      change _ = o+65+((L₁).scratch+17+(arcs).length+(balanceData L₁ target).length); omega))
  · exact fin.trans (congrArg Sum.inl (by
      change _ = o+65+((L₁).scratch+17+(data).length)
      simp only [eq,List.length_append,Nat.add_assoc]))
  · exact Frame.savedList all _ rfl
  intro i hi
  exact (keep i (by omega)).trans ((congrFun mem i).trans (fr i (by omega)))

end GraphAlgorithms.Congestion.Network.Regional
