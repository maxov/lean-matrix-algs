import Algorithms.Graph.FairFlow.EmitMapped
import Algorithms.Graph.Congestion.AdjacencyLayout

/-! Within each six-word edge record the source weight has offset
two and the target weight has offset five. Subtracting the pool
base before checking parity handles odd directory addresses too. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] {G : Network V E}
    {w p q a m : ℕ} {s : D} {U : Finset V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
variable {order : Fin m ≃ E} {v : V}
local notation "pool" => Incidences.limit a N m

def offset (order : Fin m ≃ E) (a n : ℕ) (i : E ⊕ E) :=
  BucketTable.valueAt (Incidences.slot order a n) i - (a+n)

theorem offset_parity (order : Fin m ≃ E) (a n : ℕ) (i : E ⊕ E) :
    offset order a n i % 2 = Sum.elim (fun _ => 0) (fun _ => 1) i := by
  cases i <;> simp only [offset,BucketTable.valueAt,Incidences.slot,Sum.elim_inl,Sum.elim_inr] <;> omega

def emitSource : Block :=
  .seq (.op (.alu .wordSub 17 ![17,16])) <| .seq (.op (.alu .wordMod 17 ![17,6]))
    (.branch (belowLength 17 1) emitMapped .skip)

theorem Mapping.source (h : Mapping U q s) (i : E ⊕ E)
    (row : s.regs 2 = .inl (localIndex U (G.endpoint i))) (hv : G.endpoint i ∈ U)
    (nodes : s.regs 16 = .inl (a+N)) (two : s.regs 6 = .inl 2)
    (addr : s.regs 17 = .inl (BucketTable.valueAt (Incidences.slot order a N) i))
    (tag : s.regs 20 = .inl (enumV (G.neighbor i)).val) (cost : s.regs 8 = .inr (G.capacityAt i))
    (ptr : s.regs 4 = .inl p) (wide : 2 < 2^w) (space : pool ≤ q) (low : q+N ≤ p)
    (room : p+(edgeRecord G U i).length < 2^w) :
    let xs := edgeRecord G U i
    ∃ t, ExecWithin w emitSource s t 14 ∧ t.regs 4 = .inl (p+xs.length) ∧
      OutputsSlice t.mem p xs ∧ Outside s t p xs.length := by
  have fit := Incidences.space enumV order (a := a) (by omega : pool < 2^w)
  have bound := ((fit.nodes i).2.trans fit.fit)
  have le : a+N ≤ BucketTable.valueAt (Incidences.slot order a N) i := by
    cases i <;> simp only [BucketTable.valueAt,Incidences.slot] <;> omega
  have sub := exec_wordSub (dst := 17) addr nodes bound le
  let d := s.set 17 (.inl (offset order a N i))
  have mod := exec_wordMod (s := d) (a := 17) (b := 6) (dst := 17)
    (i := offset order a N i) (j := 2) rfl two (by unfold offset BucketTable.valueAt; omega)
    wide (by decide)
  let u := d.set 17 (.inl (offset order a N i % 2))
  have test := wordLt_eval (s := u) (idx := 17) (len := 1)
    (by omega : offset order a N i % 2 < 2^w) (by omega : 1 < 2^w) rfl h.one
  rw [offset_parity] at test
  have left := ((localIndex_lt hv).trans_le (card_le_univ _)).trans (by omega : N < 2^w)
  have map : Mapping U q u := ⟨h.one,h.base,h.zero,h.size,h.keys⟩
  cases i with
  | inl i =>
    obtain ⟨t,go,last,out,fr⟩ := map.emit (v := G.dst i) (x := G.cap i)
      row tag cost ptr low left room
    exact ⟨t,sub.within.seq (mod.within.seq (.branch_pos (test.trans (by rfl)) go)),last,out,fr⟩
  | inr i =>
    exact ⟨u,⟨4,by decide,sub.seq (mod.seq (.branch_neg (test.trans (by rfl)) .skip))⟩,
      ptr,by simp [edgeRecord,OutputsSlice],fun _ _ => rfl⟩

end GraphAlgorithms.Congestion.Network.Regional
