import Algorithms.Matrix.Indexed.BitGather
import Algorithms.Foundations.Sequence.Suborder
import Algorithms.Graph.Congestion.SplitRegion

/-! Decode just the signs in the region. The compact vector is in the
order induced by stable splitting, including for non-contiguous regions. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic Finset RAMLib.Sequence
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} [Fintype V] [DecidableEq V] {A : Finset V}
    {w p q a : ℕ} {s : D}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V

def regionOrder (A : Finset V) := suborder (Fintype.equivFin V).symm A

def column (A : Finset V) (f : V → ℝ) : Cells :=
  List.ofFn (fun i => .inr (f (regionOrder A i)))

theorem column_eq (A : Finset V) (f : V → ℝ) :
    column A f = (vertexOrder A).map (fun x => .inr (f x)) :=
  suborder_map (Fintype.equivFin V).symm A (fun x => Sum.inr (f x))

theorem column_length (A : Finset V) (f : V → ℝ) : (column A f).length = A.card := by
  simp [column]

def signValue (bit : Bool) : ℚ := if bit then 1 else -1

def roundSigns : Block :=
  .seq (.op (.copy 9 14)) <| .seq (.op (.alu .wordAdd 22 ![14,2])) <|
  .seq (.op (.copy 6 18)) (Indexed.BitGather.gather signValue)

theorem roundSigns_spec (ε : V → Bool) (zero : s.regs 0 = .inl 0) (one : s.regs 1 = .inl 1)
    (base : s.regs 20 = .inl a) (cur : s.regs 14 = .inl p) (len : s.regs 2 = .inl A.card)
    (tmp : s.regs 18 = .inl q) (gap : a+N ≤ q) (sep : p+A.card ≤ q) (room : q+A.card < 2^w)
    (wide : 1 < 2^w) (data : OutputsSlice s.mem p (vertices enumV A))
    (bits : ∀ v ∈ A, s.mem (a+(enumV v).val) = .inl (ε v).toNat) :
    ∃ t, ExecWithin w roundSigns s t (A.card*11+5) ∧
      OutputsSlice t.mem q (column A (fun v => SC.sg (ε v))) ∧
      Kernel.Outside s t q A.card := by
  have start := exec_copy (dst := 9) cur (by omega : p < 2^w)
  have stop := exec_wordAdd (x := s.set 9 (.inl p)) (a := 14) (b := 2) (dst := 22)
    (u := p) (v := A.card) cur len (by omega : p+A.card < 2^w)
  let d := (s.set 9 (.inl p)).set 22 (.inl (p+A.card))
  have dest := exec_copy (s := d) (dst := 6) (a := 18) (n := q) tmp (by omega : q < 2^w)
  let u := d.set 6 (.inl q)
  have size : (vertexOrder A).length = A.card := (vertexOrder_perm A).length_eq.trans (length_toList _)
  have tbl : Indexed.BitGather.Table enumV ε (vertexOrder A) a u :=
    ⟨zero,one,base,fun v hv => bits v (mem_toList.mp ((vertexOrder_perm A).mem_iff.mp hv))⟩
  obtain ⟨t,run,out,fr⟩ := Indexed.BitGather.gather_spec enumV ε (vertexOrder A) signValue
    (p := p) (q := q) tbl rfl (by rw [size]; rfl) rfl gap (by omega) (by omega) wide (.inl (by omega)) data
  rw [size] at run fr
  have go := start.within.seq (stop.within.seq (dest.within.seq run))
  refine ⟨t,go.mono (by omega),?_,fr⟩
  rw [column_eq]
  have eq (b : Bool) : (signValue b : ℝ) = SC.sg b := by cases b <;> simp [signValue,SC.sg]
  simpa only [eq] using out

end GraphAlgorithms.Congestion.Network.Traversal
