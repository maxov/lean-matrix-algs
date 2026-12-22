import Algorithms.Graph.FairFlow.ZipColumn
import Algorithms.Matrix.Vector.Shift

/-! Remove the cut from the active set, then overwrite the cut
with the weights on the surviving vertices. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} [Fintype V] [DecidableEq V] {A W C : Finset V} {s : D}
    {p z w : ℕ} {d : V → ℝ}
local notation "N" => Fintype.card V

def excludeFlags := (Scalar.neg.bind (Scalar.shift 1)).mulRight

def updateWeights : Block :=
  .seq (.op (.alu .wordSub 4 ![18,3])) <| .seq (.op (.copy 5 4)) <|
  .seq (zipColumn 18 excludeFlags) <| .seq (.op (.copy 4 18))
    (zipColumn 6 Scalar.mul)

theorem updateWeights_spec (h : Kernel.Bounds s A.card) (sz : s.regs 3 = .inl N)
    (tmp : s.regs 18 = .inl (z+N)) (ptr : s.regs 6 = .inl p)
    (low : z+N+A.card ≤ p) (room : p+A.card < 2^w)
    (active : OutputsSlice s.mem z (flags A W)) (cut : OutputsSlice s.mem (z+N) (flags A C))
    (weight : OutputsSlice s.mem p (column A d)) :
    ∃ t, ExecWithin w updateWeights s t (A.card*23+9) ∧
      OutputsSlice t.mem z (flags A (W \ C)) ∧ OutputsSlice t.mem (z+N) (column A (masked (W \ C) d)) ∧
      (∀ j ∈ ([0,1,2,6,18,22] : List Reg), t.regs j = s.regs j) ∧
      Kernel.Outside s t z (N+A.card) := by
  have bound := card_le_univ A
  have addr := exec_wordSub (w := w) (dst := 4) tmp sz (by omega) (by omega)
  rw [Nat.add_sub_cancel] at addr
  let a := s.set 4 (.inl z)
  have src := exec_copy (s := a) (dst := 5) (a := 4) (n := z) rfl (by omega : z < 2^w)
  let b := a.set 5 (.inl z)
  obtain ⟨u,go,flags',keep,mem⟩ := zipColumn_spec (s := b) (w := w) (lhs := 18)
    (r := z) (p := z+N) (q := z) excludeFlags ⟨h.one,h.len⟩ tmp rfl rfl (by decide)
    (by omega) (by omega) (by omega) (by omega) (by omega) cut active
    (z := fun v => if v ∈ W \ C then 1 else 0) (by
      intro v _
      by_cases hw : v ∈ W <;> by_cases hc : v ∈ C <;> simp [hw,hc])
  have dst := exec_copy (dst := 4) ((keep 18 (by decide)).trans tmp) (by omega : z+N < 2^w)
  let c := u.set 4 (.inl (z+N))
  have col : OutputsSlice c.mem p (column A d) :=
    Algebraic.Record.keepSlice weight (fun j hj _ => mem j (by omega))
  obtain ⟨t,run,out,k,fr⟩ := zipColumn_spec (s := c) (w := w) (lhs := 6)
    (r := z+N) (p := p) (q := z) Scalar.mul
    ⟨(keep 1 (by decide)).trans h.one,(keep 2 (by decide)).trans h.len⟩
    ((keep 6 (by decide)).trans ptr) (keep 5 (by decide)) rfl (by decide)
    (by omega) (by omega) (by omega) (by omega) (by omega) col flags'
    (z := masked (W \ C) d) (by
      intro v _
      by_cases hv : v ∈ W \ C <;> simp [masked,hv])
  refine ⟨t,(addr.seq (src.seq (go.seq (dst.seq run)))).within.mono ?_,
    Algebraic.Record.keepSlice flags' ?_,out,?_,fun i hi =>
      (fr i (by omega)).trans (mem i (by omega))⟩
  · change 1+(1+((1+(A.card*13+2))+(1+(1+(A.card*10+2))))) ≤ _
    omega
  · intro j _ hj
    rw [flags,column_length] at hj
    exact fr j (by omega)
  intro j hj
  simp at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> exact (k _ (by decide)).trans (keep _ (by decide))

end GraphAlgorithms.Congestion.Network.Traversal
