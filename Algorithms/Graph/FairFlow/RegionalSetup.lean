import Algorithms.Graph.FairFlow.RegionalHeader
import Algorithms.Graph.FairFlow.TerminalPage

/-! Prepare the regional solver from a workspace address, the number
of selected leaves, the live arc count and the number of levels. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Workspace RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Network V E} {b p w : ℕ} {ps : List (V → V)} {U : Finset V}
    {c : Option Bool → V → ℝ} {nn : ∀ i v, v ∈ U → 0 ≤ c i v}
    {s : Data real 11}
local notation "m" => arcCount G U c nn
local notation "size" => rowPitch U.card m ps.length

def configure : Code real 11 :=
  .seq (.op (.const 8 (.word 24))) <| .seq (.op (.alu .wordAdd 8 ![0,8])) <|
  .seq (.op (.const 9 (.word 3))) (.op (.alu .wordAdd 2 ![2,9]))

def setup (b : ℕ) (a : ℚ) : Code real 11 :=
  .seq configure (.seq (writeArguments b a) pair)

structure Start (s : Data real 11) (p n e k : ℕ) : Prop where
  ptr : s.regs 0 = .inl p
  one : s.regs 1 = .inl 1
  leaves : s.regs 2 = .inl n
  arcs : s.regs 3 = .inl e
  levels : s.regs 4 = .inl k

def setupTime (n k : ℕ) := 4*Order.orderDepth ((k+1)*(n+3)*2)+2203

theorem setup_spec (a : ℚ) (h : Start s p U.card m (ps.length+1))
    (room : p+Segment.space size ≤ 2^w) :
    ∃ t, ExecWithin w (setup b a) s t (setupTime U.card ps.length) ∧
      OutputsSlice t.mem (p+24) (arguments b U.card m ps.length a) ∧
      OutputsSlice t.mem (Segment.page p size 0) [.inl (U.card+1),.inl (U.card+2)] ∧
      Start t p U.card m (ps.length+1) ∧ t.regs 6 = .inl size ∧ t.regs 8 = .inl (p+88) ∧
      t.regs 7 = .inl (Segment.page p size 1) ∧ t.regs 5 = .inl (Segment.page p size 2) ∧
      ∀ j, j < p+24 ∨ p+154 ≤ j → t.mem j = s.mem j := by
  have bound : U.card+3 ≤ size := by
    unfold rowPitch LevelOrder.pitch Balance.stride LevelOrder.records
    rw [Nat.succ_mul ps.length]
    omega
  have space := room
  rw [Segment.space] at space
  have := Segment.fit size
  let d := (((s.set 8 (.inl 24)).set 8 (.inl (p+24))).set 9 (.inl 3)).set 2 (.inl (U.card+3))
  have init : Exec w configure s d 4 := by
    unfold configure
    exact thenDo 3 (exec_word (by omega : 24 < 2^w)) <|
      thenDo 2 (exec_wordAdd (u := p) (v := 24) (by exact h.ptr) rfl (by omega)) <|
      thenDo 1 (exec_word (by omega : 3 < 2^w))
        (exec_wordAdd (u := U.card) (v := 3) (by exact h.leaves) rfl (by omega))
  obtain ⟨u,go,out,pitch,base,keep,mem⟩ := writeArguments_spec (b := b) (s := d) a
    ⟨h.one,rfl,h.arcs,h.levels⟩ room rfl
  obtain ⟨t,last,keys,n,x,y,same,rest⟩ := pair_spec room ((keep 1 (by decide)).trans h.one)
    (keep 2 (by decide)) bound pitch base
  have len : (arguments b U.card m ps.length a).length = 64 := List.length_ofFn
  refine ⟨t,(init.within.seq (go.seq last.within)).mono (by unfold setupTime; omega),
    Record.keepSlice out (fun j _ hj => rest j (by omega)),keys,⟨?_,?_,n,?_,?_⟩,
    (same 6 (by decide)).trans pitch,(same 8 (by decide)).trans base,x,y,
    fun j hj => (rest j (by omega)).trans (mem j (by omega))⟩
  · exact (same 0 (by decide)).trans ((keep 0 (by decide)).trans h.ptr)
  · exact (same 1 (by decide)).trans ((keep 1 (by decide)).trans h.one)
  · exact (same 3 (by decide)).trans ((keep 3 (by decide)).trans h.arcs)
  exact (same 4 (by decide)).trans ((keep 4 (by decide)).trans h.levels)

end GraphAlgorithms.Congestion.Network.Regional
