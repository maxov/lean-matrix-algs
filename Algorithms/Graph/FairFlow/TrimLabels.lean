import Algorithms.Graph.FairFlow.BeginGame
import Algorithms.Matrix.Indexed.ScatterFlags
import Algorithms.Graph.Congestion.WithLabels

/-! Label removed vertices with word zero. Active vertices and vertices
outside the region share the missing-label sentinel. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} [DecidableEq V] [Fintype V] {A W : Finset V}
    {p j r w z n : ℕ} {s : D} {e : V ≃ Fin n}

def markRemoved : Block :=
  .seq (.op (.load 22 0)) <| .seq (.op (.alu .wordSub 6 ![18,22]))
    (SparseCopy.fromValues SparseCopy.labelFlag)

theorem markRemoved_spec (pos : 0 < n) (zero : s.regs 0 = .inl 0) (one : s.regs 1 = .inl 1)
    (off : s.regs 11 = .inr 0) (sz : s.mem 0 = .inl n) (tmp : s.regs 18 = .inl (z+n))
    (sep : p+n ≤ j) (lo : j+A.card ≤ z) (hi : z+n < 2^w)
    (src : OutputsSlice s.mem j (vertices e A)) (act : OutputsSlice s.mem z (flags A W)) :
    Fills e (fun _ => e.symm ⟨0,pos⟩) A (A \ W) p j r w s markRemoved (A.card*11+4) := by
  intro d load same start stop dst _
  have keep := Frame.saved load.within
  have size := exec_read (dst := 22) ((keep 0 (by decide)).trans zero)
    ((congrFun same _).trans sz) (Nat.two_pow_pos w) (decide_eq_true (by omega : n < 2^w))
  have addr := exec_wordSub (s := d.set 22 (.inl n)) (a := 18) (b := 22) (dst := 6)
    (i := z+n) (j := n) ((keep 18 (by decide)).trans tmp) rfl hi (by omega)
  rw [Nat.add_sub_cancel] at addr
  let u := (d.set 22 (.inl n)).set 6 (.inl z)
  have len := (vertexOrder_perm A).length_eq.trans (length_toList _)
  have bound : A.card ≤ n := (card_le_univ A).trans_eq (Fintype.card_eq.mpr ⟨e⟩ |>.trans (Fintype.card_fin _))
  rw [flags,column_eq] at act
  obtain ⟨v,write,labels,fr⟩ := SparseCopy.labels_spec (s := u) (w := w) (xs := vertexOrder A)
    (e := e) (lo := 0) (hi := n) (p := p) (j := j) (a := z)
    (val := fun v => if v ∈ W then 1 else 0)
    ((keep 11 (by decide)).trans off) ((keep 0 (by decide)).trans zero) rfl (Nat.two_pow_pos w)
    (by omega) dst ((keep 1 (by decide)).trans one) start (by rw [len]; exact stop) rfl
    sep (by omega) (by omega) (by omega)
    (by change OutputsSlice d.mem _ _; rw [same]; exact src)
    (by change OutputsSlice d.mem _ _; rw [same]; exact act)
  rw [len] at write
  refine ⟨v,(size.within.seq (addr.within.seq write)).mono (by omega),?_,?_,fr.mem⟩
  · intro x hx
    have val := labels x ((vertexOrder_perm A).mem_iff.mpr (mem_toList.mpr hx))
    by_cases hw : x ∈ W <;> simpa [restricted,hx,hw,Boundary.key] using val
  intro i hi
  simp at hi
  rw [fr.reg i (by simp [SparseCopy.spare,hi])]
  simp [u,Data.set,hi]

end GraphAlgorithms.Congestion.Network.Traversal
