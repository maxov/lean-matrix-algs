import Algorithms.Graph.FairFlow.PruneTests
import Algorithms.Matrix.Indexed.Select

/-! A compact membership column selects the matching vertex keys
in the inherited order, including when the result is empty. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} [Fintype V] [DecidableEq V] {A U W : Finset V} {s : D}
    {p j q w : ℕ}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V

def memberVec (A U : Finset V) : Vec (Fintype.card ↥A) :=
  fun i => if (regionOrder A i).val ∈ U then 1 else 0

theorem selected_vertices (sub : U ⊆ A) :
    (Select.selected (memberVec A U)).map (fun i => Sum.inl (selection A i).val) =
      vertices enumV U := by
  have ids : List.ofFn (fun i => (regionOrder A i).val) = vertexOrder A := by
    simpa using regionOrder_map A (@id V)
  rw [List.ofFn_eq_map] at ids
  rw [vertices,Stable.keys_eq,← vertexOrder_filter sub,← ids,List.filter_map,List.map_map]
  unfold Select.selected
  congr 1
  apply List.filter_congr
  intro i _
  by_cases hv : (regionOrder A i).val ∈ U <;> simp [Select.keep,memberVec,hv]

theorem selectVertices (sub : U ⊆ A) (head : Bounds s A.card)
    (zero : s.regs 11 = .inr 0) (idx : s.regs 3 = .inl 0)
    (dest : s.regs 4 = .inl p) (keys : s.regs 14 = .inl j) (base : s.regs 6 = .inl q)
    (src : OutputsSlice s.mem j (vertices enumV A)) (mask : OutputsSlice s.mem q (flags A U))
    (lo : j+A.card ≤ p) (before : q+A.card ≤ p) (fit : N < 2^w) (room : p+U.card < 2^w) :
    ∃ t, ExecWithin w (Select.run (some 14)) s t (A.card*11+2) ∧
      t.regs 4 = .inl (p+U.card) ∧ OutputsSlice t.mem p (vertices enumV U) ∧ Outside s t p U.card := by
  have len := Fintype.card_coe A
  have size := congrArg List.length (selected_vertices sub)
  rw [List.length_map,vertices_length] at size
  have data : Holds s q (memberVec A U) := by
    intro i
    simpa [flags,column,memberVec] using mask i.val (by
      simp only [flags,column,List.length_ofFn]; exact i.isLt)
  obtain ⟨t,go,pos,out,_,fr⟩ := Select.run_spec (src := some 14) (n := Fintype.card ↥A)
    (y := fun i => Sum.inl (selection A i).val) (by rwa [len]) zero idx dest
    ⟨by decide,j,keys,by omega,selection_keys A src⟩
    (fun i => decide_eq_true ((selection A i).isLt.trans fit)) base (by omega) data (by omega)
  rw [len] at go
  rw [size] at pos fr
  rw [selected_vertices sub] at out
  exact ⟨t,go,pos,out,fr⟩

end GraphAlgorithms.Congestion.Network.Traversal
