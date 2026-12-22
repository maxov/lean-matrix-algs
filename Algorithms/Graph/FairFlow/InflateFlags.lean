import Algorithms.Graph.FairFlow.RegionColumn
import Algorithms.Matrix.Indexed.Inflate

/-! Return the source side of a compact proposal to the parent
region. Removed vertices receive zero until the trim expansion. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} [Fintype V] [DecidableEq V] {A U W : Finset V} {s : D}
    {p j q w : ℕ}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V

theorem flags_fields (A U : Finset V) :
    flags A U = Select.fields (vertexOrder A) (bit U) := column_eq A _

theorem flags_compact (sub : U ⊆ A) (W : Finset V) :
    flags U W = Select.compact (vertexOrder A) (bit U) (bit W) := by
  rw [flags_fields,← vertexOrder_filter sub,Select.compact]
  congr 1
  apply List.filter_congr
  intro v _
  by_cases h : v ∈ U <;> simp [bit,h]

omit [Fintype V] in
theorem flags_padded (sub : W ⊆ U) :
    Select.padded (bit U) (bit W) = bit W := by
  funext v
  by_cases hv : v ∈ W
  · simp [Select.padded,bit,hv,sub hv]
  simp [Select.padded,bit,hv]

theorem inflateFlags (sub : U ⊆ A) (inside : W ⊆ U)
    (one : s.regs 1 = .inl 1) (zero : s.regs 11 = .inr 0)
    (cur : s.regs 3 = .inl q) (stop : s.regs 7 = .inl (q+A.card))
    (src : s.regs 5 = .inl j) (dst : s.regs 4 = .inl p)
    (mask : OutputsSlice s.mem q (flags A U)) (data : OutputsSlice s.mem j (flags U W))
    (lo : q+A.card ≤ p) (hi : p+A.card ≤ j) (fit : j+U.card < 2^w) :
    ∃ t, ExecWithin w Select.inflate s t (A.card*10+2) ∧
      OutputsSlice t.mem p (flags A W) ∧ Outside s t p A.card := by
  have len := (vertexOrder_perm A).length_eq.trans (length_toList _)
  rw [flags_fields] at mask ⊢
  rw [flags_compact sub] at data
  have run := Select.inflate_spec (w := w) one zero cur (by rw [len]; exact stop)
    src dst mask data (by omega) (by omega) (by rw [← flags_compact sub,flags,column_length]; exact fit)
  rw [len,flags_padded inside] at run
  exact run

end GraphAlgorithms.Congestion.Network.Traversal
