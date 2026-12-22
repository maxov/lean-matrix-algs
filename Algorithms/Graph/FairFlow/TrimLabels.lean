import Algorithms.Graph.FairFlow.BeginGame
import Algorithms.Matrix.Indexed.ScatterFlags
import Algorithms.Matrix.Indexed.MaskedCopy
import Algorithms.Graph.Congestion.WithLabels

/-! Read compact membership flags and scatter labels for either
side. The removed side uses a single label. The surviving vertices
retain their individual labels from the preceding hierarchy row. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} [DecidableEq V] [Fintype V] {A W : Finset V}
    {p j r w z n : ℕ} {s : D} {e : V ≃ Fin n}

def preserveRow (save : Bool) : Block := if save then .op (.copy 12 6) else .skip

def markBy (save : Bool) (op : Block) : Block :=
  .seq (preserveRow save) <| .seq (.op (.load 22 0)) <| .seq (.op (.alu .wordSub 6 ![18,22])) op

def markRemoved := markBy false (SparseCopy.fromValues SparseCopy.labelFlag)

theorem markBy_spec {P : V → V} {R : Finset V} {op : Block} {cost : ℕ} {save : Bool}
    (zero : s.regs 0 = .inl 0) (one : s.regs 1 = .inl 1)
    (off : s.regs 11 = .inr 0) (sz : s.mem 0 = .inl n) (tmp : s.regs 18 = .inl (z+n))
    (hi : z+n < 2^w) (fit : save = true → r < 2^w)
    (write : ∀ u : D, u.regs 11 = .inr 0 → u.regs 0 = .inl 0 → u.regs 22 = .inl n →
      u.regs 5 = .inl p → u.regs 1 = .inl 1 → u.regs 3 = .inl j →
      u.regs 7 = .inl (j+(vertexOrder A).length) → u.regs 6 = .inl z →
      z+(vertexOrder A).length < 2^w → u.mem = s.mem →
      (save = true → u.regs 12 = .inl r) →
      ∃ v, ExecWithin w op u v cost ∧
        (∀ x ∈ vertexOrder A, v.mem (p+(e x).val) = .inl (Boundary.key (restricted e P R x))) ∧
        Frame (M := real) SparseCopy.spare (SparseCopy.targets e p (vertexOrder A)) u v) :
    Fills e P A R p j r w s (markBy save op) (cost+2+save.toNat) := by
  intro d load same start stop dst prev
  obtain ⟨d',prep,live,ptr,mem⟩ : ∃ d', ExecWithin w (preserveRow save) d d' save.toNat ∧
      (∀ i : Reg, i ≠ 12 → d'.regs i = d.regs i) ∧
      (save = true → d'.regs 12 = .inl r) ∧ d'.mem = s.mem := by
    cases save
    · exact ⟨d,⟨0,le_rfl,.skip⟩,fun _ _ => rfl,by simp,same⟩
    exact ⟨_,(exec_copy (dst := 12) prev (fit rfl)).within,
      fun _ h => Function.update_of_ne h _ _,fun _ => rfl,same⟩
  have keep (i : Reg) (ne : i ≠ 12)
      (ok : loadWeight.ops.all fun op => decide (Frame.destination op ≠ some i)) :=
    (live i ne).trans (Frame.saved load.within i ok)
  have size := exec_read (dst := 22) ((keep 0 (by decide) (by decide)).trans zero)
    ((congrFun mem _).trans sz) (Nat.two_pow_pos w) (decide_eq_true (by omega : n < 2^w))
  have addr := exec_wordSub (s := d'.set 22 (.inl n)) (a := 18) (b := 22) (dst := 6)
    (i := z+n) (j := n) ((keep 18 (by decide) (by decide)).trans tmp) rfl hi (by omega)
  rw [Nat.add_sub_cancel] at addr
  let u := (d'.set 22 (.inl n)).set 6 (.inl z)
  have len := (vertexOrder_perm A).length_eq.trans (length_toList _)
  have bound : A.card ≤ n := (card_le_univ A).trans_eq (Fintype.card_eq.mpr ⟨e⟩ |>.trans (Fintype.card_fin _))
  obtain ⟨v,run,labels,fr⟩ := write u ((keep 11 (by decide) (by decide)).trans off)
    ((keep 0 (by decide) (by decide)).trans zero) rfl ((live 5 (by decide)).trans dst) ((keep 1 (by decide) (by decide)).trans one)
    ((live 3 (by decide)).trans start) (by rw [len]; exact (live 7 (by decide)).trans stop)
    rfl (by omega) mem ptr
  refine ⟨v,(prep.seq (size.within.seq (addr.within.seq run))).mono (by omega),
    fun x hx => labels x ((vertexOrder_perm A).mem_iff.mpr (mem_toList.mpr hx)),?_,
    fun i hi => (fr.mem i hi).trans (congrFun (mem.trans same.symm) i)⟩
  intro i hi
  simp at hi
  rw [fr.reg i (by simp [SparseCopy.spare,hi])]
  simp [u,Data.set,hi,live i (by simp [hi])]

theorem markRemoved_spec (pos : 0 < n) (zero : s.regs 0 = .inl 0) (one : s.regs 1 = .inl 1)
    (off : s.regs 11 = .inr 0) (sz : s.mem 0 = .inl n) (tmp : s.regs 18 = .inl (z+n))
    (sep : p+n ≤ j) (lo : j+A.card ≤ z) (hi : z+n < 2^w)
    (src : OutputsSlice s.mem j (vertices e A)) (act : OutputsSlice s.mem z (flags A W)) :
    Fills e (fun _ => e.symm ⟨0,pos⟩) A (A \ W) p j r w s markRemoved (A.card*11+4) := by
  have len := (vertexOrder_perm A).length_eq.trans (length_toList _)
  apply markBy_spec (save := false) (cost := A.card*11+2) zero one off sz tmp hi (by simp)
  intro u h0 hz big dst unit start stop addr fit same _
  rw [flags,column_eq] at act
  obtain ⟨v,write,labels,fr⟩ := SparseCopy.labels_spec (s := u) (w := w) (xs := vertexOrder A)
    (e := e) (lo := 0) (hi := n) (p := p) (j := j) (a := z)
    (val := fun v => if v ∈ W then 1 else 0)
    h0 hz big (Nat.two_pow_pos w) (by omega) dst unit start stop addr
    sep (by omega) (by omega) fit (by rw [same]; exact src) (by rw [same]; exact act)
  rw [len] at write
  refine ⟨v,write,?_,fr⟩
  intro x hx
  have inside := mem_toList.mp ((vertexOrder_perm A).mem_iff.mp hx)
  by_cases hw : x ∈ W <;> simpa [restricted,inside,hw,Boundary.key] using labels x hx

def markActive := markBy true (SparseCopy.fromValues SparseCopy.maskedRead)

theorem markActive_spec {P : V → V} (zero : s.regs 0 = .inl 0) (one : s.regs 1 = .inl 1)
    (off : s.regs 11 = .inr 0) (sz : s.mem 0 = .inl n) (tmp : s.regs 18 = .inl (z+n))
    (sep : p+n ≤ r) (gap : r+n ≤ j) (lo : j+A.card ≤ z) (hi : z+n < 2^w)
    (row : OutputsSlice s.mem r (Refinement.row e P))
    (src : OutputsSlice s.mem j (vertices e A)) (act : OutputsSlice s.mem z (flags A W)) :
    Fills e P A W p j r w s markActive (A.card*11+5) := by
  have len := (vertexOrder_perm A).length_eq.trans (length_toList _)
  apply markBy_spec (save := true) (cost := A.card*11+2) zero one off sz tmp hi (by omega)
  intro u h0 _ big dst unit start stop addr fit same prev
  rw [flags,column_eq] at act
  obtain ⟨v,write,labels,fr⟩ := SparseCopy.maskedCopy_spec (s := u) (w := w) (xs := vertexOrder A)
    (e := e) (r := r) (hi := n) (p := p) (j := j) (a := z)
    (val := fun v => if v ∈ W then 1 else 0) (label := fun v => (e (P v)).val)
    h0 (prev rfl) big (by omega) (fun _ => by omega) sep (by omega)
    (fun x => (congrFun same _).trans (row_column row x)) dst unit start stop addr
    (by omega) (by omega) (by omega) fit (by rw [same]; exact src) (by rw [same]; exact act)
  rw [len] at write
  refine ⟨v,write,?_,fr⟩
  intro x hx
  by_cases hw : x ∈ W <;> simpa [restricted,hw,Boundary.key] using labels x hx

end GraphAlgorithms.Congestion.Network.Traversal
