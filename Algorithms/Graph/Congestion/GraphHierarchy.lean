import Algorithms.Graph.Congestion.SeedHierarchy
import Algorithms.Graph.Congestion.MaskedHierarchy

/-! Build all raw partition rows directly from the three graph arrays.
The caller supplies the two addresses, dimensions and level count.
The local mask routine can use auxiliary data below the directory,
including the tape, throughout the computation. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Sequence RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [DecidableEq V] [Fintype V] {G : Network V E}
    {a m w p b r : ℕ} {order : Fin m ≃ E} {s t : Data real 25}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
local notation "top" => Incidences.limit a N m
open RAMLib.Registers

def startGraph : Code real 25 :=
  .seq (.op (.const 15 (.word 72))) <| .seq (.op (.alu .wordMul 15 ![15,24]))
    (rename (localReg 1) setupHierarchy)

structure Ready (G : Network V E) (order : Fin m ≃ E) (a b w : ℕ)
    (s t : Data real 25) : Prop where
  weights : WeightInput G enumV (Incidences.lists G order) a (Incidences.limit a N m) w (view (localReg 1) t)
  head : Header (layout N b ((Incidences.limit a N m)+N+N) 0) (view (localReg 1) t)
  first : OutputsSlice t.mem ((Incidences.limit a N m)+N) (Refinement.row enumV id)
  keep : ∀ j, 3 ≤ j → j < a ∨ (Incidences.limit a N m)+N+N ≤ j → t.mem j = s.mem j
  count : t.regs 24 = .inl b

theorem startGraph_spec (input : Incidences.Input (view (localReg 1) s) N a p)
    (data : OutputsSlice s.mem p (G.indexedBy order).cells)
    (count : s.regs 24 = .inl b) (sep : p+3*m+3 ≤ a) (wide : 72 < 2^w)
    (fit : bound (top+N+N) N b < 2^w) :
    ∃ t, ExecWithin w startGraph s t (N*18+m*27+35) ∧ Ready G order a b w s t := by
  unfold bound depth at fit
  have literal := exec_word (s := s) (dst := 15) wide
  let u := s.set 15 (.inl 72)
  have mul := exec_wordMul (s := u) (a := 15) (b := 24) (dst := 15) (i := 72) (j := b)
    rfl count wide (by omega) (by omega)
  let v := u.set 15 (.inl (depth b))
  have init : Incidences.Input (view (localReg 1) v) N a p :=
    ⟨⟨input.one,input.len⟩,input.zero,input.dir,input.graph⟩
  obtain ⟨d,setup,out,head,first,fr⟩ := setupHierarchy_spec (G := G) (order := order)
    (b := b) init data rfl sep (by omega : top+N+N+N < 2^w)
  obtain ⟨t,run,eq,k⟩ := invokeWithin (x := v) (Nat.le_add_right 24 1) setup
  change view (localReg 1) t = d at eq
  subst d
  exact ⟨t,(literal.within.seq (mul.within.seq run)).mono (by omega),
    out,head,first,fr,(k 24 (by decide)).trans count⟩

variable [Fintype E] [FairRoutine V E] {k H endAt : ℕ} {game : Block}

def fromGraph (game : Block) : Code real 25 := .seq startGraph (fromMasks game)

def graphCost (n m b H : ℕ) := n*18+m*27+35+totalCost b n m (H+86)

/-- Persistent portion of the weight header, sufficient for locating
the partition rows once the traversal has finished. -/
structure Locations (n a p : ℕ) (s : Data real 25) : Prop where
  size : s.mem 0 = .inl n
  dir : s.mem 1 = .inl a
  table : s.mem 2 = .inl p

theorem fromGraphUsing_spec {body : Code real 25} {cost : ℕ} {tape : Tape V b k}
    (input : Incidences.Input (view (localReg 1) s) N a p)
    (data : OutputsSlice s.mem p (G.indexedBy order).cells)
    (count : s.regs 24 = .inl b) (sep : p+3*m+3 ≤ a) (wide : 72 < 2^w)
    (run : ∀ u, Ready G order a b w s u →
      ∃ t, ExecWithin w body u t cost ∧
        OutputsSlice t.mem (top+N) ((id::(G.generate b k tape).1).flatMap (Refinement.row enumV)) ∧
        t.regs 24 = .inl 0 ∧ ∀ j, j < top+N+N ∨ endAt ≤ j → t.mem j = u.mem j)
    (limit : bound (top+N+N) N b ≤ endAt) (room : endAt < 2^w) :
    ∃ t, ExecWithin w (.seq startGraph body) s t (N*18+m*27+35+cost) ∧
      OutputsSlice t.mem (top+N) ((id::(G.generate b k tape).1).flatMap (Refinement.row enumV)) ∧
      t.regs 24 = .inl 0 ∧ Locations N a top t ∧
      ∀ j, 3 ≤ j → j < a ∨ endAt ≤ j → t.mem j = s.mem j := by
  obtain ⟨u,setup,h⟩ := startGraph_spec input data count sep wide (limit.trans_lt room)
  obtain ⟨t,run,out,last,fr⟩ := run u h
  have low := h.weights.lower
  refine ⟨_,setup.seq run,out,last,⟨(fr 0 (.inl (by omega))).trans h.weights.ncell,
    (fr 1 (.inl (by omega))).trans h.weights.dir,
    (fr 2 (.inl (by omega))).trans h.weights.dest⟩,?_⟩
  intro j lo hj
  have le : a ≤ top := by unfold Incidences.limit; omega
  unfold bound at limit
  exact (fr j (by omega)).trans (h.keep j lo (by omega))

theorem fromGraph_spec {tape : Tape V b k}
    (input : Incidences.Input (view (localReg 1) s) N a p)
    (data : OutputsSlice s.mem p (G.indexedBy order).cells)
    (count : s.regs 24 = .inl b) (sep : p+3*m+3 ≤ a) (wide : 72 < 2^w)
    (games : ∀ u, Ready G order a b w s u →
      SC.During (G.advance b k) (Masks G b k w (top+N+N) H endAt u game) b ([],[]) tape)
    (limit : bound (top+N+N) N b ≤ endAt) (room : endAt < 2^w) :
    ∃ t, ExecWithin w (fromGraph game) s t (graphCost N m b H) ∧
      OutputsSlice t.mem (top+N) ((id::(G.generate b k tape).1).flatMap (Refinement.row enumV)) ∧
      t.regs 24 = .inl 0 ∧ Locations N a top t ∧
      ∀ j, 3 ≤ j → j < a ∨ endAt ≤ j → t.mem j = s.mem j := by
  unfold fromGraph graphCost
  refine fromGraphUsing_spec input data count sep wide ?_ limit room
  intro u h
  obtain ⟨t,run,out,last,fr⟩ := maskedHierarchy (Incidences.adjacency order G) h.weights le_rfl
    h.first (games u h) limit room h.head h.count
  rw [show Fintype.card E = m from (Fintype.card_congr order.symm).trans (Fintype.card_fin m)] at run
  exact ⟨t,run,out,last,fr⟩

end GraphAlgorithms.Congestion.Network.Traversal
