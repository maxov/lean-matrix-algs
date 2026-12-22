import Algorithms.Graph.FairFlow.InflateFlags
import Algorithms.Graph.FairFlow.ResumeTrim

/-! Expand page 17 directly into the first retired spoke column.
Keep the mask intact for the final union with removed vertices. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {a n k p q j z r w h d b : ℕ} {s : D}
variable {V : Type} [Fintype V] [DecidableEq V] {A U W : Finset V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
open Workspace

def padTrim : Block := .seq resumeTrim Select.inflate

theorem padTrim_spec (sub : U ⊆ A) (inside : W ⊆ U)
    (one : s.regs 1 = .inl 1) (ptr : s.regs 19 = .inl (p+3)) (stride : s.regs 6 = .inl a)
    (data : OutputsSlice s.mem p (resumeCells z A.card d))
    (mask : OutputsSlice s.mem d (flags A U))
    (cut : OutputsSlice s.mem (Segment.page (p+3) a 17) (flags U W))
    (low : d+A.card ≤ z) (hi : z+A.card ≤ p) (len : U.card ≤ a)
    (room : p+3+Segment.space a ≤ 2^w) :
    ∃ t, ExecWithin w padTrim s t (A.card*10+19) ∧
      t.regs 0 = .inl 0 ∧ t.regs 1 = .inl 1 ∧ t.regs 22 = .inl z ∧
      OutputsSlice t.mem z (flags A W) ∧ Outside s t z A.card := by
  obtain ⟨u,go,mem,nil,unit,saved,zero,cur,stop,src,dst⟩ :=
    resumeTrim_spec one ptr stride data low (by omega) room
  obtain ⟨le,fit⟩ := Segment.page_bounds (p+3) a 17
  obtain ⟨t,run,out,fr⟩ := inflateFlags sub inside unit zero cur stop src dst
    (by rw [mem]; exact mask) (by rw [mem]; exact cut) low (by omega)
    ((Nat.add_le_add_left len _).trans_lt (fit.trans_le room))
  have reg := Frame.saved run
  exact ⟨t,(go.within.seq run).mono (by omega),(reg 0 rfl).trans nil,(reg 1 rfl).trans unit,
    (reg 22 rfl).trans saved,out,fun x hx => (fr x hx).trans (congrFun mem x)⟩

end GraphAlgorithms.Congestion.Network.Regional
