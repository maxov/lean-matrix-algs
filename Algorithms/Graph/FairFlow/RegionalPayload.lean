import Algorithms.Graph.FairFlow.RegionalSetup
import Algorithms.Graph.FairFlow.RegionalRun

/-! The caller supplies two arrays and the runtime dimensions. The
solver constructs its control data and preserves the base, stride,
unit register and the number of leaves and edges for decoding. -/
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

local notation "answer" => candidate G b ps U c nn
local notation "ord" => Equiv.symm (Fintype.equivFin E)

def slots : Fin 6 ↪ Fin 11 := ⟨![7,8,4,5,9,10],by
  intro i j
  fin_cases i <;> fin_cases j <;> decide⟩

def fromPayload (b : ℕ) (a : ℚ) : Code real 11 :=
  .seq (setup b a) <| .seq (.op (.copy 7 0)) (Balance.segmentProgram slots)

theorem fromPayload_spec {a : ℚ} (pos : 0 < b) (depth : ps.length ≤ b)
    (ok : G.ComputedCall a b ps U c nn) (h : Start s p U.card m (ps.length+1))
    (input : Payload G ps U c nn p s.mem) (room : p+Segment.space size ≤ 2^w) :
    ∃ t, ExecWithin w (fromPayload b a) s t
        (setupTime U.card ps.length+1+10*G.scheduledFee b ps U c a) ∧
      t.mem (p+24+59) = .inr 1 ∧
      OutputsSlice t.mem (Segment.page p size 17) (flags U (leaves answer.1)) ∧
      OutputsSlice t.mem (Segment.page p size 19)
        ((edges G ord (regionOrder U) c nn).map (fun i => .inr (answer.2 i))) ∧
      (∀ j, j < p ∨ p+Segment.space size ≤ j → t.mem j = s.mem j) ∧
      t.regs 0 = .inl p ∧ t.regs 1 = .inl 1 ∧ t.regs 2 = .inl U.card ∧
      t.regs 3 = .inl m ∧ t.regs 6 = .inl size := by
  obtain ⟨u,go,args,keys,start,pitch,data,_,_,keep⟩ := setup_spec (b := b) a h room
  have bound : 4 ≤ size := Nat.le_add_left _ _
  have small (i : Page) (lo : 1 ≤ i.val) : p+154 ≤ Segment.page p size i := by
    have := Nat.le_mul_of_pos_left size lo
    unfold Segment.page base
    omega
  have ready : Prepared G b ps U c nn a p u.mem :=
    ⟨⟨Record.keepSlice input.owners (fun j hj _ => keep j (.inr ((small 1 (by decide)).trans hj))),
      Record.keepSlice input.graph (fun j hj _ => keep j (.inr ((small 2 (by decide)).trans hj)))⟩,args,keys⟩
  have fit := Segment.fit size
  have wide := room
  rw [Segment.space] at wide
  have cp := exec_copy (dst := 7) start.ptr (by omega : p < 2^w)
  obtain ⟨t,call,bit,cut,flow,fr,regs⟩ := run (s := u.set 7 (.inl p))
    slots pos depth ok ready room rfl data
  refine ⟨t,(go.seq (cp.within.seq call)).mono (by omega),bit,cut,flow,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    exact (fr j hj).trans (keep j (by unfold Segment.space at hj; omega))
  · exact (regs 0 (by decide)).trans start.ptr
  · exact (regs 1 (by decide)).trans start.one
  · exact (regs 2 (by decide)).trans start.leaves
  · exact (regs 3 (by decide)).trans start.arcs
  exact (regs 6 (by decide)).trans pitch

end GraphAlgorithms.Congestion.Network.Regional
