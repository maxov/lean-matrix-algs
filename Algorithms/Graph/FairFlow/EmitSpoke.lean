import Algorithms.Graph.FairFlow.SpokeRecords
import Algorithms.Graph.FairFlow.EmitMapped
import Algorithms.Graph.FairFlow.PruneTests

/-! Read one vertex key and its spoke weight in parallel. The
ordinary edge emitter handles the local lookup and both filters. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] {G : Network V E}
    {w p q a m : ℕ} {s : D} {U : Finset V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
variable {A : Finset V} {c : Option Bool → V → ℝ} {j z : ℕ} {i : Option Bool}
local notation "n" => Fintype.card (Subtype (· ∈ A))

structure SpokeInput (A U : Finset V) (q j : ℕ) (s : D) : Prop extends Mapping U q s where
  len : s.regs 7 = .inl A.card
  src : s.regs 9 = .inl j
  data : OutputsSlice s.mem j (Network.vertices (Fintype.equivFin V) A)

def readSpoke : Block :=
  .seq (loadAt 20 22 9 3) <| .seq (loadAt 8 22 10 3) (.op (.alu .wordAdd 3 ![3,1]))

def emitSpoke : Block := .seq readSpoke emitMapped

theorem SpokeInput.emit (h : SpokeInput A U q j s) (r : Fin n) {f : V → ℝ}
    (row : s.regs 2 = .inl (U.card+(hubIndex i).val)) (cur : s.regs 3 = .inl r.val)
    (ptr : s.regs 4 = .inl p) (base : s.regs 10 = .inl z)
    (data : OutputsSlice s.mem z (Traversal.column A f))
    (fit : N+2 < 2^w) (low : q+N ≤ p) (keys : j+A.card ≤ p) (weights : z+A.card ≤ p)
    (room : p+(liveSpoke U i f (regionOrder A r)).length < 2^w) :
    let xs := liveSpoke U i f (regionOrder A r)
    ∃ t, ExecWithin w emitSpoke s t 16 ∧ t.regs 3 = .inl (r.val+1) ∧
      t.regs 4 = .inl (p+xs.length) ∧ OutputsSlice t.mem p xs ∧ Outside s t p xs.length := by
  have len := Fintype.card_coe A
  have small := (selection A r).isLt.trans (by omega : N < 2^w)
  have rd := exec_loadWordAt (tmp := 22) (dst := 20) h.src cur (by omega) small
    (selection_keys A h.data r)
  let d := (s.set 22 (.inl (j+r.val))).set 20 (.inl (selection A r).val)
  have cell : s.mem (z+r.val) = .inr (f (regionOrder A r)) := by
    simpa [Traversal.column] using data r.val (by simp only [Traversal.column,List.length_ofFn]; exact r.isLt)
  have load := exec_loadFieldAt (s := d) (base := 10) (index := 3) (tmp := 22) (dst := 8)
    (a := z) (i := r.val) base cur (by omega : z+r.val < 2^w) cell
  let u := (d.set 22 (.inl (z+r.val))).set 8 (.inr (f (regionOrder A r)))
  have inc := exec_wordAdd (x := u) (dst := 3) (a := 3) (b := 1)
    (u := r.val) (v := 1) cur h.one (by omega : r.val+1 < 2^w)
  let e := u.set 3 (.inl (r.val+1))
  have start : Exec w readSpoke s e 5 := rd.seq (load.seq inc)
  have map : Mapping U q e := ⟨h.one,h.base,h.zero,h.size,h.keys⟩
  have size := card_le_univ U
  obtain ⟨t,run,last,out,fr⟩ := map.emit (v := (regionOrder A r).val)
    (x := f (regionOrder A r)) (i := U.card+(hubIndex i).val) row rfl rfl ptr low (by omega) room
  exact ⟨t,start.within.seq run,Frame.saved run 3 rfl,last,out,fr⟩

end GraphAlgorithms.Congestion.Network.Regional
