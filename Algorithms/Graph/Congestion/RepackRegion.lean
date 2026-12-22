import Algorithms.Graph.Congestion.SplitRegion
import Algorithms.Matrix.Indexed.PackGroup

/-! Replace the front of the pending vertex array by its two children.
Only the active prefix is copied to scratch and back. The two lengths
are recovered from the boundary returned by the stable partition. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} [DecidableEq V] [Fintype V] {A B : Finset V}
    {n a p q w : ℕ} {s : D} (e : V ≃ Fin n)

def routeChildren : Block :=
  .seq (.op (.copy 3 14)) <| .seq (.op (.alu .wordAdd 7 ![14,2])) <|
  .seq (.op (.copy 5 18)) Stable.splitKeys

def repack : Block :=
  .seq routeChildren <|
  .seq (.op (.alu .wordSub 22 ![13,18])) <| .seq (.op (.alu .wordSub 21 ![2,22])) <|
  .seq (.op (.copy 4 14)) (Kernel.copy 18)

theorem routeChildren_spec (sub : B ⊆ A)
    (one : s.regs 1 = .inl 1) (base : s.regs 6 = .inl a) (zero : s.regs 11 = .inr 0)
    (mask : ∀ v ∈ A, s.mem (a+(e v).val) = .inr (if v ∈ B then 1 else 0))
    (cur : s.regs 14 = .inl p) (len : s.regs 2 = .inl A.card) (tmp : s.regs 18 = .inl q)
    (gap : a+n ≤ q) (sep : p+A.card ≤ q) (room : q+A.card < 2^w)
    (src : OutputsSlice s.mem p (vertices e A)) :
    ∃ t, ExecWithin w routeChildren s t (A.card*20+10) ∧
      t.regs 13 = .inl (q+B.card) ∧ t.regs 5 = .inl (q+A.card) ∧
      OutputsSlice t.mem q (vertices e B) ∧ OutputsSlice t.mem (q+B.card) (vertices e (A \ B)) ∧
      Kernel.Outside s t q A.card := by
  have start := exec_copy (dst := 3) cur (by omega : p < 2^w)
  have stop := exec_wordAdd (x := s.set 3 (.inl p)) (a := 14) (b := 2) (dst := 7)
    (u := p) (v := A.card) cur len (by omega : p+A.card < 2^w)
  let d := (s.set 3 (.inl p)).set 7 (.inl (p+A.card))
  have dest := exec_copy (s := d) (dst := 5) (a := 18) (n := q) tmp (by omega : q < 2^w)
  let u := d.set 5 (.inl q)
  obtain ⟨z,split,mid,last,left,right,fr⟩ := split_region (s := u) (a := a) (p := p) (q := q)
    e sub one base zero mask rfl rfl rfl gap (by omega) room (.inl sep) src
  have first := start.within.seq (stop.within.seq (dest.within.seq split))
  exact ⟨z,first.mono (by omega),mid,last,left,right,fr⟩

theorem repack_spec (sub : B ⊆ A)
    (one : s.regs 1 = .inl 1) (base : s.regs 6 = .inl a) (zero : s.regs 11 = .inr 0)
    (mask : ∀ v ∈ A, s.mem (a+(e v).val) = .inr (if v ∈ B then 1 else 0))
    (cur : s.regs 14 = .inl p) (len : s.regs 2 = .inl A.card) (tmp : s.regs 18 = .inl q)
    (gap : a+n ≤ q) (sep : p+A.card ≤ q) (room : q+A.card < 2^w)
    (src : OutputsSlice s.mem p (vertices e A)) :
    ∃ t, ExecWithin w repack s t (A.card*27+16) ∧
      t.regs 22 = .inl B.card ∧ t.regs 21 = .inl (A \ B).card ∧
      OutputsSlice t.mem p (vertices e B ++ vertices e (A \ B)) ∧
      ∀ j, (j < p ∨ p+A.card ≤ j) → (j < q ∨ q+A.card ≤ j) → t.mem j = s.mem j := by
  have card := card_le_card sub
  have size := card_sdiff_add_card_eq_card sub
  obtain ⟨z,first,mid,_,left,right,fr⟩ := routeChildren_spec e sub one base zero mask
    cur len tmp gap sep room src
  have saved (i : Reg) (h : routeChildren.ops.all
        (fun op => decide (Frame.destination op ≠ some i))) := Frame.saved first i h
  have subL := exec_wordSub (dst := 22) mid ((saved 18 (by decide)).trans tmp)
    (by omega : q+B.card < 2^w) (by omega)
  rw [Nat.add_sub_cancel_left] at subL
  have subR := exec_wordSub (s := z.set 22 (.inl B.card)) (dst := 21) (a := 2) (b := 22)
    (i := A.card) (j := B.card) ((saved 2 (by decide)).trans len) rfl (by omega : A.card < 2^w) card
  rw [← card_sdiff_of_subset sub] at subR
  let v := (z.set 22 (.inl B.card)).set 21 (.inl (A \ B).card)
  have setDst := exec_copy (s := v) (a := 14) (dst := 4) (n := p)
    ((saved 14 (by decide)).trans cur) (by omega : p < 2^w)
  have data : OutputsSlice z.mem q (vertices e B ++ vertices e (A \ B)) :=
    joinSlices left (by rw [vertices_length]; exact right)
  obtain ⟨t,copy,out,k,rest⟩ := Kernel.copySlice (s := v.set 4 (.inl p)) (n := A.card)
    (src := 18) (p := p) (q := q) (w := w)
    ⟨(saved 1 (by decide)).trans one,(saved 2 (by decide)).trans len⟩ rfl
    ((saved 18 (by decide)).trans tmp) (by decide) (by omega) (by omega) room.le
    (.inr (by omega)) (by rw [List.length_append,vertices_length,vertices_length]; omega)
    data (by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact Stable.keys_valid e (vertexOrder B) (by omega) x h
      exact Stable.keys_valid e (vertexOrder (A \ B)) (by omega) x h)
  refine ⟨t,(first.seq (subL.seq (subR.seq (setDst.seq copy))).within).mono (by omega),
    k 22 (by decide),k 21 (by decide),out,?_⟩
  exact fun j h g => (rest j h).trans (fr j g)

end GraphAlgorithms.Congestion.Network
