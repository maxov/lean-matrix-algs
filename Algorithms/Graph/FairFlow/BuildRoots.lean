import Algorithms.Matrix.Workspace.Template
import Algorithms.Graph.FairFlow.ForestInput

/-! Generate the empty directory, initial stack and restart records from the vertex count. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance.ForestScan
open MatrixAlgorithms MatrixAlgorithms.Workspace RAMLib RAMLib.Algebraic RAMLib.Sequence
open Indexed.Transfers Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [Fintype E] {G : Network V E} {a w : ℕ} {s t : Machine}

def rootFields : List Template.Field := [.one,.zero,.index,.zero,.zero,.value]

theorem starts_eq (V : Type) [Fintype V] (a : ℕ) :
    Template.rows (Fintype.card V) (base a 11) 6 (.inr 0) [.pointer] = starts V a := by
  simp only [Template.rows,starts,stackOrder,List.reverse_reverse,List.ofFn_eq_map,
    List.map_map,Function.comp_def,root,loc,Equiv.apply_symm_apply,List.map_cons,
    List.map_nil,Template.cell]
  exact List.flatMap_pure_eq_map _ _

theorem blanks_eq (V : Type) [Fintype V] (a : ℕ) :
    Template.rows (Fintype.card V) (base a 11) 6 (.inr 0) rootFields = blanks V := by
  simp only [Template.rows,blanks,stackOrder,List.reverse_reverse,List.ofFn_eq_map,
    List.flatMap_map,rootRow,loc,Equiv.apply_symm_apply,rootFields,
    List.map_cons,List.map_nil,Template.cell]

def buildRoots : Workspace.Program :=
  .seq (Template.build 34 11 37 9 6 [.one]) <|
  .seq (Template.build 34 11 37 10 6 [.pointer]) (Template.build 34 11 37 11 6 rootFields)

theorem buildRoots_spec (ready : Workspace.Ready w a s) (size : 8*Fintype.card V < a)
    (count : get s 34 = .inl (Fintype.card V)) (zero : get s 37 = .inr 0) :
    ∃ t, ExecWithin w buildRoots s t (30+34*Fintype.card V) ∧
      (∀ v : V, t.mem (dir a v) = .inl 1) ∧ OutputsSlice t.mem (base a 10) (starts V a) ∧
      OutputsSlice t.mem (base a 11) (blanks V) ∧ Before a s t 9 := by
  have := ready.fit
  have room : base a 11+Fintype.card V*6 < 2^w := by change 64+11*a+_ < _; omega
  have num : Fintype.card V < a := by omega
  have small : 6 < 2^w := by omega
  obtain ⟨m,init,ones,e⟩ := Template.build_spec (i := 9) (fs := [.one]) ready count
    (ready.ptr 11) zero num (by simp; omega) small room
  obtain ⟨d,stack,ptrs,f⟩ := Template.build_spec (i := 10) (fs := [.pointer]) (e.ready ready)
    ((congrFun e.regs _).trans count) ((e.ready ready).ptr 11) ((congrFun e.regs _).trans zero)
    num (by simp; omega) small room
  have g := f.regs.trans e.regs
  obtain ⟨t,rows,values,r⟩ := Template.build_spec (i := 11) (fs := rootFields) (ready.keep g)
    ((congrFun g _).trans count) ((ready.keep g).ptr 11) ((congrFun g _).trans zero)
    num (by simp [rootFields]; omega) small room
  rw [starts_eq] at ptrs
  rw [blanks_eq] at values
  refine ⟨t,(init.seq (stack.seq rows)).mono ?_,?_,(r.packed ptrs (by decide)).data,values.data,
    ((e.before le_rfl).thenWrite f (by decide)).thenWrite r (by decide)⟩
  · simp only [rootFields,List.length_cons,List.length_nil]; omega
  intro v
  have h := (r.packed (f.packed ones (by decide)) (by decide)).data
  have eq : Template.rows (Fintype.card V) (base a 11) 6 (.inr 0) [.one] =
      List.replicate (Fintype.card V) (.inl 1) := by
    trans (List.finRange (Fintype.card V)).map (fun _ => (.inl 1 : Cell))
    · exact List.flatMap_pure_eq_map _ _
    simp
  rw [eq] at h
  have cell := h (loc v) (by rw [List.length_replicate]; exact (Fintype.equivFin V v).isLt)
  rw [List.getElem_replicate] at cell
  exact cell

end GraphAlgorithms.Congestion.Network.Balance.ForestScan
