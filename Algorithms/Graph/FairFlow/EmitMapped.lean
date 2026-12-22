import Algorithms.Graph.FairFlow.IncidenceRecords
import Algorithms.Machine.Algebraic.Array

/-! Ordinary edges and all three spokes use the same table lookup
and the same two tests for emitting a live coordinate triple. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] {G : Network V E}
    {w p q a m : ℕ} {s : D} {U : Finset V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V

structure Mapping (U : Finset V) (q : ℕ) (s : D) : Prop where
  one : s.regs 1 = .inl 1
  base : s.regs 5 = .inl q
  zero : s.regs 11 = .inr 0
  size : s.regs 12 = .inl (Fintype.card V)
  keys : ∀ v, s.mem (q+(Fintype.equivFin V v).val) = .inl (lookupKey U v)

theorem Mapping.keep {t : D} (h : Mapping U q s)
    (reg : ∀ i : Reg, i ∈ ([1,5,11,12] : List Reg) → t.regs i = s.regs i)
    (mem : ∀ j, q ≤ j → j < q+N → t.mem j = s.mem j) : Mapping U q t :=
  ⟨(reg 1 (by decide)).trans h.one,(reg 5 (by decide)).trans h.base,
    (reg 11 (by decide)).trans h.zero,(reg 12 (by decide)).trans h.size,
    fun v => (mem _ (by omega) (by omega)).trans (h.keys v)⟩

def emitMapped : Block := .seq (loadAt 20 22 5 20) COO.Stream.emitLive

theorem Mapping.emit {i : ℕ} {v : V} {x : ℝ} (h : Mapping U q s)
    (row : s.regs 2 = .inl i) (tag : s.regs 20 = .inl (enumV v).val)
    (cost : s.regs 8 = .inr x) (ptr : s.regs 4 = .inl p)
    (low : q+N ≤ p) (left : i < 2^w)
    (room : p+(COO.Stream.liveEntry N i (lookupKey U v) x).length < 2^w) :
    let xs := COO.Stream.liveEntry N i (lookupKey U v) x
    ∃ t, ExecWithin w emitMapped s t 11 ∧ t.regs 4 = .inl (p+xs.length) ∧
      OutputsSlice t.mem p xs ∧ Outside s t p xs.length := by
  have right := (lookup_le U v).trans_lt (by omega : N < 2^w)
  have read := exec_loadWordAt (tmp := 22) (dst := 20) h.base tag (by omega) right (h.keys v)
  let d := (s.set 22 (.inl (q+(enumV v).val))).set 20 (.inl (lookupKey U v))
  obtain ⟨t,run,last,out,_,fr⟩ := COO.Stream.emitLive_spec (s := d) h.one h.zero h.size row
    rfl cost ptr (by omega) left right room
  exact ⟨t,read.within.seq run,last,out,fr⟩

end GraphAlgorithms.Congestion.Network.Regional
