import Algorithms.Matrix.Vector.Update
import Algorithms.Graph.Congestion.Theory.LeafLabels
import Algorithms.Matrix.Indexed.Stable

/-! Route the vertices of an active region to the two child lists
in the order used for choosing leaf representatives. Mask entries
outside the active region need not be initialized. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} [DecidableEq V] [Fintype V] {A B : Finset V}
    {n a p q w : ℕ} {s : D} (e : V ≃ Fin n)

def vertices (A : Finset V) := Stable.keys e (vertexOrder A)

theorem vertices_length (A : Finset V) : (vertices e A).length = A.card := by
  rw [vertices,Stable.keys_length,(vertexOrder_perm _).length_eq,length_toList]

theorem vertexOrder_left (sub : B ⊆ A) :
    Stable.side (fun x => decide (x ∈ B)) (vertexOrder A) true = vertexOrder B := by
  simpa [Stable.side] using vertexOrder_filter sub

theorem vertexOrder_right (A B : Finset V) :
    Stable.side (fun x => decide (x ∈ B)) (vertexOrder A) false = vertexOrder (A \ B) := by
  rw [← vertexOrder_filter (sdiff_subset : A \ B ⊆ A),Stable.side]
  apply List.filter_congr
  intro x hx
  have mem := mem_toList.mp ((vertexOrder_perm A).mem_iff.mp hx)
  simp [mem]

theorem split_region (sub : B ⊆ A)
    (one : s.regs 1 = .inl 1) (base : s.regs 6 = .inl a) (zero : s.regs 11 = .inr 0)
    (mask : ∀ v ∈ A, s.mem (a+(e v).val) = .inr (if v ∈ B then 1 else 0))
    (cur : s.regs 3 = .inl p) (limit : s.regs 7 = .inl (p+A.card)) (dst : s.regs 5 = .inl q)
    (gap : a+n ≤ q) (fit : p+A.card < 2^w) (room : q+A.card < 2^w)
    (sep : p+A.card ≤ q ∨ q+A.card ≤ p)
    (src : OutputsSlice s.mem p (vertices e A)) :
    ∃ t, ExecWithin w Stable.splitKeys s t (A.card*20+7) ∧
      t.regs 13 = .inl (q+B.card) ∧ t.regs 5 = .inl (q+A.card) ∧
      OutputsSlice t.mem q (vertices e B) ∧ OutputsSlice t.mem (q+B.card) (vertices e (A \ B)) ∧
      Kernel.Outside s t q A.card := by
  let mark := fun x => decide (x ∈ B)
  have m : Stable.Mask e mark (vertexOrder A) a s := by
    refine ⟨one,base,zero,fun x hx => ?_⟩
    have mem := mem_toList.mp ((vertexOrder_perm A).mem_iff.mp hx)
    exact ⟨_,mask x mem,by by_cases h : x ∈ B <;> simp [mark,h]⟩
  have len (C : Finset V) : (vertexOrder C).length = C.card :=
    (vertexOrder_perm C).length_eq.trans (length_toList _)
  obtain ⟨t,run,_,mid,last,out,fr⟩ := Stable.split_spec e mark (vertexOrder A) m cur
    (by rw [len]; exact limit) dst gap (by rw [len]; exact fit) (by rw [len]; exact room)
    (by rw [len]; exact sep) src
  dsimp only [mark] at mid out
  rw [len] at run last fr
  rw [vertexOrder_left sub,len] at mid
  rw [vertexOrder_left sub,vertexOrder_right] at out
  obtain ⟨l,r⟩ := splitCells out
  rw [Stable.keys_length,len] at r
  exact ⟨t,run,mid,last,l,r,fr⟩

end GraphAlgorithms.Congestion.Network
