import Algorithms.Matrix.Indexed.GroupStream
import Algorithms.Graph.Congestion.WriteLabels

/-! Install one complete level from its length-prefixed terminal
regions. A temporary list of indexed writes follows those regions.
The previous rows and region lists survive the installation. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open RAMLib RAMLib.Sequence RAMLib.Algebraic MatrixAlgorithms Indexed.GroupStream Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [FairRoutine V E]
    {n p q w : ℕ} {s : D} (e : V ≃ Fin n) (G : Network V E) (b c : ℕ)

def regions (r : Record V) (tape : Fin (depth b) → Draw V b c) :=
  (G.levelLabels b c r.1 tape).groups.flatMap (input e)

def installLevel : Block :=
  .seq (.op (.copy 5 7)) <| .seq emitAll <| .seq (.op (.copy 6 5)) <|
  .seq (.op (.copy 3 7)) writeLabels

theorem installLevel_spec (r : Record V) (tape : Fin (depth b) → Draw V b c)
    (unit : s.regs 1 = .inl 1) (dest : s.regs 4 = .inl (q+r.1.length*n))
    (start : s.regs 3 = .inl p) (stop : s.regs 7 = .inl (p+(G.regions e b c r tape).length))
    (before : q+r.1.length*n+n ≤ p) (room : p+n*4 < 2^w)
    (prev : OutputsSlice s.mem q (r.1.flatMap (Refinement.row e)))
    (src : OutputsSlice s.mem p (G.regions e b c r tape)) :
    let a := p+(G.regions e b c r tape).length
    ∃ t, ExecWithin w installLevel s t (n*25+7) ∧
      OutputsSlice t.mem q ((G.advance b c r tape).1.flatMap (Refinement.row e)) ∧
      t.regs 3 = .inl (a+n*2) ∧
      ∀ j, j < q+r.1.length*n ∨ (p ≤ j ∧ j < a) ∨ a+n*2 ≤ j → t.mem j = s.mem j := by
  intro a
  let l := G.levelLabels b c r.1 tape
  have len : size l.groups = n := by
    change l.writes.length = n
    exact (G.leafLabels_root r.1 b c vertexOrder vertexOrder_perm tape).2.1.trans
      ((Fintype.card_congr e).trans (Fintype.card_fin _))
  have bound : a ≤ p+n*2 := Nat.add_le_add_left
    ((bounds e l.groups).1.trans_eq (by rw [len])) _
  have lo : p ≤ a := Nat.le_add_right ..
  have fit : a < 2^w := by omega
  have copy := exec_copy (dst := 5) stop fit
  let d := s.set 5 (.inl a)
  obtain ⟨z,run,ptr,pairs,fr⟩ := emitAll_spec (s := d) (w := w) (q := a) e
    (by omega : n < 2^w) l.groups unit start stop rfl fit (by rw [len]; omega) (.inl le_rfl) src
  rw [len] at run ptr fr
  have keep : z.regs 7 = .inl a := (Frame.saved run 7 (by decide)).trans stop
  have copyEnd := exec_copy (dst := 6) ptr (by omega : a+n*2 < 2^w)
  have copyStart := exec_copy (s := z.set 6 (.inl (a+n*2))) (a := 7) (dst := 3)
    (n := a) keep fit
  let u := (z.set 6 (.inl (a+n*2))).set 3 (.inl a)
  have old : OutputsSlice u.mem q (r.1.flatMap (Refinement.row e)) := by
    apply Algebraic.Record.keepSlice prev
    intro j _ hi
    rw [Algebraic.Record.cells_length _ (Refinement.row_length e)] at hi
    exact fr j (.inl (by omega))
  have writes : OutputsSlice u.mem a (labelWrites e l) := by
    rw [labelWrites,BlockLabels.writes,List.flatMap_assoc]
    exact pairs
  obtain ⟨t,scatter,out,last,frame⟩ := G.write_level (s := u) (p := a) e b c r tape
    ((Frame.saved run 1 (by decide)).trans unit) ((Frame.saved run 4 (by decide)).trans dest)
    rfl rfl (by omega) (by omega : a+n*2 < 2^w) old writes
  refine ⟨t,(copy.within.seq (run.seq (copyEnd.within.seq (copyStart.within.seq scatter)))).mono
    (by omega),out,last,?_⟩
  intro j hj
  exact (frame j (by omega)).trans (fr j (by omega))

end GraphAlgorithms.Congestion.Network
