import Algorithms.Graph.Congestion.RightDecision
import Algorithms.Graph.Congestion.WeightedHierarchy

/-! The remaining local procedure only produces the trim mask.
Both weights, the zero test, depth comparison, vertex routing and
all recursive control are part of the surrounding machine. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Sequence RAMLib.Algebraic RAMLib.Registers Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [FairRoutine V E]
    {G : Network V E} {n b k w a p r H endAt : ℕ} {q : Buckets V (E ⊕ E)} {game : Block}

theorem Produces.divide {d : D} {e : V ≃ Fin n} {x : Region V b k} {l : Layout n}
    {ps : List (V → V)} {extra : Finset V → D → Prop}
    (make : Produces G ps l e x w H endAt d extra game (Marked G ps l e))
    (input : WeightInput G e q a p w d) (adj : G.Adjacency q)
    (row : OutputsSlice d.mem r (Refinement.row e (last id ps)))
    (sep : p+n ≤ r) (addr : l.base = r+n+n) (dep : x.remaining ≤ l.depth)
    (limit : l.limit ≤ endAt) (room : endAt < 2^w) :
    Divides G ps l e x w (H+49) endAt d extra (.seq game rightWeight) := by
  intro i A tape xs ys u z reach fit pos active wt aux safe
  obtain ⟨v,first,ready,h,marked,keep⟩ := make i A tape xs ys u reach fit pos active wt aux safe
  have data : WeightInput G e q a p w v := input.keep (fun j hi => keep j (.inl (by omega)))
  have prev : OutputsSlice v.mem r (Refinement.row e (last id ps)) := by
    apply Algebraic.Record.keepSlice row
    intro j _ hi
    rw [Refinement.row_length] at hi
    exact keep j (.inl (by omega))
  obtain ⟨t,run,out,measured,divided,fr⟩ := ready.right h marked data adj
    (limit.trans_lt room) addr sep prev (reach.fits dep)
  refine ⟨t,(first.seq run).mono ?_,out,measured,divided,
    fun j hj => (fr j (hj.imp_right (limit.trans ·))).trans (keep j hj)⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (by simp [regionCharge,z,Nat.mul_add]) _

variable {s : Data real 25}

def Masks (G : Network V E) (b k w j H endAt : ℕ) (s : Data real 25) (game : Block)
    (state : Record V) (t : Fin (depth b) → Draw V b k) :=
  let l := layout (Fintype.card V) b j state.1.length
  let e := Fintype.equivFin V
  state.1.length < b → ∀ d, Rows b j endAt s state d →
    Produces G state.1 l e (root t) w H endAt d (fun _ _ => True) game (Marked G state.1 l e)

def fromMasks (game : Block) := hierarchy (decideRegion weigh (.seq game rightWeight))

theorem maskedHierarchy {tape : Tape V b k}
    (adj : G.Adjacency q) (input : WeightInput G (Fintype.equivFin V) q a p w (view (localReg 1) s))
    (sep : p+Fintype.card V ≤ r) (first : OutputsSlice s.mem r (Refinement.row (Fintype.equivFin V) id))
    (games : SC.During (G.advance b k) (Masks G b k w (r+Fintype.card V) H endAt s game)
      b ([],[]) tape)
    (limit : bound (r+Fintype.card V) (Fintype.card V) b ≤ endAt) (room : endAt < 2^w)
    (head : Header (layout (Fintype.card V) b (r+Fintype.card V) 0) (view (localReg 1) s))
    (count : s.regs 24 = .inl b) :
    let result := G.generate b k tape
    ∃ t, ExecWithin w (fromMasks game) s t
        (totalCost b (Fintype.card V) (Fintype.card E) (H+86)) ∧
      OutputsSlice t.mem r ((id::result.1).flatMap (Refinement.row (Fintype.equivFin V))) ∧
      t.regs 24 = .inl 0 ∧ ∀ j, j < r+Fintype.card V ∨ endAt ≤ j → t.mem j = s.mem j := by
  refine weightedHierarchy (game := .seq game rightWeight) (H := H+49) adj input sep first
    (games.mono ?_) limit room head count
  intro state t make hi d rows
  obtain ⟨stored,prev⟩ := rows.previous input sep first
  exact (make hi d rows).divide stored adj prev (sep.trans (Nat.le_add_right ..))
    (by simp [layout]; omega) le_rfl ((fits_level _ hi).trans limit) room

end GraphAlgorithms.Congestion.Network.Traversal
