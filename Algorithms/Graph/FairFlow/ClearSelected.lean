import Algorithms.Graph.FairFlow.NumberSelected

/-! Reset just the selected entries, preserving the end pointer
and vertex count while reusing the key stream. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] {G : Network V E}
    {w p q a m : ℕ} {s : D} {U : Finset V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
variable {k : ℕ}

def rewindKeys : Block :=
  .seq (.op (.copy 10 4)) <| .seq (.op (.copy 2 21)) <| .seq (.op (.copy 3 13)) <|
  .seq (.op (.alu .wordAdd 7 ![13,21])) (.op (.copy 22 12))

def clearSelected : Block :=
  .seq rewindKeys <| .seq (SparseCopy.write false) <|
    .seq (.op (.copy 4 10)) (.op (.copy 21 2))

theorem clearSelected_spec
    (one : s.regs 1 = .inl 1) (endAt : s.regs 4 = .inl p) (base : s.regs 5 = .inl q)
    (size : s.regs 12 = .inl N) (src : s.regs 13 = .inl k) (num : s.regs 21 = .inl U.card)
    (gap : q+N ≤ k) (le : k+U.card ≤ p) (fit : p < 2^w)
    (keys : OutputsSlice s.mem k (Network.vertices enumV U)) :
    ∃ t, ExecWithin w clearSelected s t (U.card*8+9) ∧
      t.regs 4 = .inl p ∧ t.regs 21 = .inl U.card ∧
      (∀ v ∈ vertexOrder U, t.mem (q+(enumV v).val) = .inl N) ∧
      ∀ j, j ∉ SparseCopy.targets enumV q (vertexOrder U) → t.mem j = s.mem j := by
  let d := ((((s.set 10 (.inl p)).set 2 (.inl U.card)).set 3 (.inl k)).set 7
    (.inl (k+U.card))).set 22 (.inl N)
  have init : Exec w rewindKeys s d 5 := by
    unfold rewindKeys
    exact thenDo 4 (exec_copy endAt fit) <|
      thenDo 3 (exec_copy (n := U.card) (by exact num) (by omega)) <|
      thenDo 2 (exec_copy (n := k) (by exact src) (by omega)) <|
      thenDo 1 (exec_wordAdd (u := k) (v := U.card) (by exact src) (by exact num) (by omega))
        (exec_copy (n := N) (by exact size) (by omega))
  have len := (vertexOrder_perm U).length_eq.trans (length_toList _)
  obtain ⟨u,go,out,fr⟩ := SparseCopy.write_spec (s := d) (load := false) (e := enumV)
    (p := q) (j := k) (w := w) (value := fun _ => N) (xs := vertexOrder U) (fun _ => rfl)
    (fun _ => by omega) base one rfl (by rw [len]; rfl) gap (by omega) keys
  rw [len] at go
  have finish := exec_copy (s := u) (dst := 4) (a := 10) (fr.reg 10 (by decide)) fit
  have restore := exec_copy (s := u.set 4 (.inl p)) (dst := 21) (a := 2) (n := U.card)
    (fr.reg 2 (by decide)) (by omega : U.card < 2^w)
  exact ⟨_,(init.within.seq (go.seq (finish.seq restore).within)).mono (by omega),
    rfl,rfl,out,fr.mem⟩

end GraphAlgorithms.Congestion.Network.Regional
