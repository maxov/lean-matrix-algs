import Algorithms.Graph.FairFlow.ApplyLayers
import Algorithms.Matrix.Vector.Shift

/-! Merge a zero-padded cut with the pruned region in a single pass.
For each vertex the new flag is cut minus survivor plus one. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} [Fintype V] [DecidableEq V] {A R : Finset V}
    {S : Finset (V ⊕ Option Bool)} {s : D} {p z w : ℕ}
local notation "N" => Fintype.card V

def includeRemoved := Scalar.sub.bind (Scalar.shift 1)

def expandCut : Block :=
  .seq (.op (.alu .wordSub 5 ![18,3])) <| .seq (.op (.copy 4 22))
    (Kernel.update (.seq (Kernel.pair 4) includeRemoved.code))

theorem expandCut_spec (sub : leaves S ⊆ A \ R) (h : Kernel.Bounds s A.card)
    (sz : s.regs 3 = .inl N) (tmp : s.regs 18 = .inl (z+N)) (ptr : s.regs 22 = .inl p)
    (low : z+N ≤ p) (room : p+A.card < 2^w)
    (survive : OutputsSlice s.mem z (flags A (A \ R)))
    (cut : OutputsSlice s.mem p (flags A (leaves S))) :
    ∃ t, ExecWithin w expandCut s t (A.card*12+5) ∧
      OutputsSlice t.mem p (flags A (expanded A R S)) ∧ Kernel.Outside s t p A.card := by
  have addr := exec_wordSub (w := w) (dst := 5) tmp sz (by omega) (by omega)
  rw [Nat.add_sub_cancel] at addr
  let d := s.set 5 (.inl z)
  have src := exec_copy (s := d) (dst := 4) (a := 22) (n := p) ptr (by omega : p < 2^w)
  let u := d.set 4 (.inl p)
  have size := Fintype.card_coe A
  have bound := card_le_univ A
  have head : Kernel.Bounds u (Fintype.card ↥A) := ⟨h.one,by rw [size]; exact h.len⟩
  obtain ⟨t,go,_,out,_,fr⟩ := Kernel.zip_spec (w := w) (lhs := 4) (out := p) (p := p)
    (q := z) includeRemoved.correct head rfl rfl rfl (by decide)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ((column_iff _).mp cut) ((column_iff _).mp survive)
  rw [size] at go fr
  refine ⟨t,(addr.within.seq (src.within.seq go.within)).mono ?_,?_,fr⟩
  · change 1+(1+(1+(A.card*12+2))) ≤ _
    omega
  rw [flags,column_iff]
  convert out using 1
  funext j
  let v := (A.equivFin.symm (physical A j)).val
  have hv : v ∈ A := (A.equivFin.symm (physical A j)).property
  change (if v ∈ expanded A R S then (1:ℝ) else 0) =
    (if v ∈ leaves S then 1 else 0) - (if v ∈ A \ R then 1 else 0) + ((1:ℚ):ℝ)
  by_cases hr : v ∈ R
  · have no : v ∉ leaves S := fun hh => (mem_sdiff.mp (sub hh)).2 hr
    simp [expanded,hr,no]
  by_cases hc : v ∈ leaves S <;> simp [expanded,hv,hr,hc]

end GraphAlgorithms.Congestion.Network.Traversal
