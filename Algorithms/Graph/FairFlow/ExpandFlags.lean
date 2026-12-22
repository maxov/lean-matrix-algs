import Algorithms.Graph.FairFlow.RegionColumn
import Algorithms.Graph.Congestion.RegionStack
import Algorithms.Matrix.Indexed.ScatterPairs

/-! Expand a compact regional result into the global traversal mask.
The keys already precede the mask in memory, so no copy is needed. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} [Fintype V] [DecidableEq V] {l : Layout (Fintype.card V)}
    {w p r : ℕ} {s : D}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V

def expandFlags : Block :=
  .seq (.op (.alu .wordSub 5 ![18,3])) <| .seq (.op (.copy 3 14)) <|
  .seq (.op (.alu .wordAdd 7 ![14,2])) <| .seq (Indexed.SparseCopy.fromValues .skip)
    (.op (.copy 6 5))

theorem expandFlags_spec (A W : Finset V)
    (one : s.regs 1 = .inl 1) (len : s.regs 2 = .inl A.card)
    (nreg : s.regs 3 = .inl N) (cur : s.regs 14 = .inl p) (tmp : s.regs 18 = .inl l.tmp)
    (values : s.regs 6 = .inl r) (low : p+A.card ≤ l.mask) (high : l.tmp ≤ r)
    (fit : r+A.card < 2^w) (src : OutputsSlice s.mem p (vertices enumV A))
    (data : OutputsSlice s.mem r (flags A W)) :
    ∃ t, ExecWithin w expandFlags s t (A.card*8+6) ∧ t.regs 6 = .inl l.mask ∧
      (∀ v ∈ A, t.mem (l.mask+(enumV v).val) = .inr (if v ∈ W then 1 else 0)) ∧
      Kernel.Outside s t l.mask N := by
  have topEq : l.tmp = l.mask+N := rfl
  have mask := exec_wordSub (dst := 5) tmp nreg (by omega : l.tmp < 2^w) (by omega)
  rw [show l.tmp-N=l.mask by omega] at mask
  let u := s.set 5 (.inl l.mask)
  have start := exec_copy (s := u) (a := 14) (dst := 3) (n := p) cur (by omega : p < 2^w)
  let v := u.set 3 (.inl p)
  have stop := exec_wordAdd (x := v) (a := 14) (b := 2) (dst := 7) (u := p) (v := A.card)
    cur len (by omega : p+A.card < 2^w)
  let d := v.set 7 (.inl (p+A.card))
  have length := (vertexOrder_perm A).length_eq.trans (length_toList _)
  rw [flags,column_eq] at data
  obtain ⟨t,write,out,fr⟩ := Indexed.SparseCopy.fields_spec (s := d) (w := w)
    (xs := vertexOrder A) (e := enumV) (val := fun v => if v ∈ W then 1 else 0)
    (p := l.mask) (j := p) (a := r) rfl one rfl (by rw [length]; rfl) values
    (.inr (by omega)) (by omega) (by omega) (by omega) src data
  rw [length] at write
  have set := exec_copy (s := t) (a := 5) (dst := 6) (n := l.mask)
    (fr.reg 5 (by unfold Indexed.SparseCopy.spare; decide)) (by omega : l.mask < 2^w)
  refine ⟨_,(mask.within.seq (start.within.seq (stop.within.seq (write.seq set.within)))).mono
    (by omega),rfl,fun x hx => out x ((vertexOrder_perm A).mem_iff.mpr (mem_toList.mpr hx)),?_⟩
  intro i hi
  apply fr.mem
  rintro ⟨x,_,rfl⟩
  dsimp only at hi
  omega

end GraphAlgorithms.Congestion.Network.Traversal
