import Algorithms.Graph.FairFlow.IncidenceRecords
import Algorithms.Matrix.Indexed.ScatterRanks
import Algorithms.Matrix.Indexed.Restore
import Algorithms.Graph.Congestion.SplitRegion

/-! Number the selected vertices from their physical key list.
Only their cells in the global label table change. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] {G : Network V E}
    {w p q a m : ℕ} {s : D} {U : Finset V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
variable {k : ℕ}

theorem lookup_at (i : ℕ) (v : V) (atKey : (vertexOrder U)[i]? = some v) : lookupKey U v = i := by
  rw [← region_list,leafList] at atKey
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp atKey
  simp [lookupKey,(regionOrder U _).property,localIndex_at]

def seekKeys : Block :=
  .seq (.op (.copy 3 13)) <| .seq (.op (.alu .wordAdd 7 ![13,20])) (.op (.copy 6 0))

def numberSelected : Block := .seq seekKeys SparseCopy.ranks

theorem numberSelected_spec
    (zero : s.regs 0 = .inl 0) (one : s.regs 1 = .inl 1)
    (base : s.regs 5 = .inl q) (src : s.regs 13 = .inl k) (num : s.regs 20 = .inl U.card)
    (gap : q+N ≤ k) (fit : k+U.card < 2^w)
    (blank : ∀ v, s.mem (q+(enumV v).val) = .inl N)
    (keys : OutputsSlice s.mem k (Network.vertices enumV U)) :
    ∃ t, ExecWithin w numberSelected s t (U.card*8+5) ∧ t.regs 6 = .inl U.card ∧
      t.regs 7 = .inl (k+U.card) ∧ (∀ v, t.mem (q+(enumV v).val) = .inl (lookupKey U v)) ∧
      ∀ j, j ∉ SparseCopy.targets enumV q (vertexOrder U) → t.mem j = s.mem j := by
  let d := ((s.set 3 (.inl k)).set 7 (.inl (k+U.card))).set 6 (.inl 0)
  have start : Exec w seekKeys s d 3 := by
    unfold seekKeys
    exact thenDo 2 (exec_copy src (by omega)) <|
      thenDo 1 (exec_wordAdd (u := k) (v := U.card) (by exact src) (by exact num) fit)
        (exec_copy (n := 0) (by exact zero) (Nat.two_pow_pos _))
  have len := (vertexOrder_perm U).length_eq.trans (length_toList _)
  obtain ⟨t,go,count,out,fr⟩ := SparseCopy.ranks_spec (s := d) (e := enumV) (w := w)
    (p := q) (j := k) (lookup_at (U := U)) base one rfl rfl
    (by rw [len]; rfl) (.inl gap) (by omega) (by omega) keys
  rw [len] at go count
  refine ⟨t,(start.within.seq go).mono (by omega),count,fr.reg 7 (by decide),?_,fr.mem⟩
  intro v
  by_cases hv : v ∈ U
  · exact out v ((vertexOrder_perm U).mem_iff.mpr (mem_toList.mpr hv))
  rw [lookupKey,ite_eq_right hv]
  refine (fr.mem _ ?_).trans (blank v)
  rintro ⟨x,hx,eq⟩
  have eq' := (enumV).injective (Fin.ext (Nat.add_left_cancel eq))
  exact hv (eq' ▸ mem_toList.mp ((vertexOrder_perm U).mem_iff.mp hx))

end GraphAlgorithms.Congestion.Network.Regional
