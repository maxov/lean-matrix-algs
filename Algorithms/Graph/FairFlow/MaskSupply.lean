import Algorithms.Graph.FairFlow.IncidentColumn
import Algorithms.Matrix.Order.MaskInput

/-! Restrict a boundary column to the surviving vertices. This is the
initial supply for pruning and also the supply after pruning. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Network V E} {A W : Finset V} {s : D} {w z r : ℕ}
local notation "N" => Fintype.card V

def maskSupply : Block :=
  .seq (.op (.alu .wordSub 23 ![18,3])) <| .seq (.op (.copy 22 15)) <|
  .seq (.op (.copy 5 15)) Tournament.applyMask

theorem maskSupply_spec (sub : W ⊆ A) (h : Kernel.Bounds s A.card)
    (len : s.regs 3 = .inl N) (tmp : s.regs 18 = .inl (z+N)) (dst : s.regs 15 = .inl r)
    (gap : z+N ≤ r) (fit : r+A.card < 2^w)
    (act : OutputsSlice s.mem z (flags A W))
    (col : OutputsSlice s.mem r (column A (G.incident (A \ W)))) :
    ∃ t, ExecWithin w maskSupply s t (A.card*10+7) ∧
      OutputsSlice t.mem r (column A (G.trimSupply A (A \ W))) ∧
      t.regs 22 = .inl r ∧ Kernel.Outside s t r A.card := by
  have subPtr := exec_wordSub (dst := 23) (w := w) tmp len (by omega) (by omega)
  rw [Nat.add_sub_cancel] at subPtr
  let d := s.set 23 (.inl z)
  have out := exec_copy (s := d) (a := 15) (dst := 22) (n := r) dst (by omega : r < 2^w)
  let u := d.set 22 (.inl r)
  have src := exec_copy (s := u) (a := 15) (dst := 5) (n := r) dst (by omega : r < 2^w)
  let v := u.set 5 (.inl r)
  have sz := Fintype.card_coe A
  have bound := card_le_univ A
  have head : Kernel.Bounds v (Fintype.card ↥A) := ⟨h.one,by rw [sz]; exact h.len⟩
  obtain ⟨t,go,res,fr⟩ := Tournament.applyMask_spec (w := w) (p := z) (q := r) (z := r) head
    rfl rfl rfl (by omega) (.inr rfl) (by omega) ((column_iff _).mp act) ((column_iff _).mp col)
  have ptr : t.regs 22 = .inl r := Frame.saved go 22 (by decide)
  rw [sz] at go fr
  refine ⟨t,(subPtr.within.seq (out.within.seq (src.within.seq go))).mono (by omega),?_,ptr,fr⟩
  rw [supply_eq G sub,column_iff]
  exact res

end GraphAlgorithms.Congestion.Network.Traversal
