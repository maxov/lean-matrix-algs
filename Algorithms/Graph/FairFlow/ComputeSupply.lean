import Algorithms.Graph.FairFlow.MaskSupply
import Algorithms.Graph.FairFlow.RoundWorkspace

/-! Compute supply from the final active flags. Reuse the original
graph and labels and write the supply in the retired matrix space. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAMLib.Registers Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] {G : Network V E}
    {b q w n m a p H endAt : ℕ} {s t : D}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
local notation "K" => confidence b b
variable [DecidableEq V] [Fintype E] [DecidableEq E] {order : Fin m ≃ E}
    {tape : Tape V b (confidence b b)} {game : Block}
local notation "top" => Incidences.limit a N m
variable {ps : List (V → V)} {l : Layout (Fintype.card V)} {x : Region V b (confidence b b)}
local notation "T" => gameRounds b (confidence b b)
variable {xs : List (Region V b (confidence b b))} {ys : List (V × List V)} {i : ℕ}
local notation "live" => RoundFrame G order q a w endAt ps l x xs ys
variable {A : Finset V} {y : Position V} {r : ℕ}

def computeSupply : Block :=
  .seq (.op (.copy 15 22)) <| .seq incidentColumn <| .seq (.op (.load 3 0)) maskSupply

theorem computeSupply_spec {W : Finset V} (h : live i s) (sub : W ⊆ x.vertices)
    (ptr : s.regs 22 = .inl r) (low : l.tmp ≤ r) (space : r+x.vertices.card ≤ endAt)
    (act : OutputsSlice s.mem l.mask (flags x.vertices W)) :
    ∃ t, ExecWithin w computeSupply s t (42*G.regionSize x.vertices+30) ∧
      (∀ j ∈ ([0,1,22] : List Reg), t.regs j = s.regs j) ∧ Kernel.Outside s t r x.vertices.card ∧
      OutputsSlice t.mem r (column x.vertices (G.trimSupply x.vertices (x.vertices \ W))) := by
  have room := h.room
  have le := h.toCall.bounds.2.2.2.bounds
  have size := h.toCall.vertices.2
  have limit := h.weights.lower
  have start := exec_copy (dst := 15) ptr (by omega : r < 2^w)
  let d := s.set 15 (.inl r)
  let row := top+N+ps.length*N
  have addr : l.base = row+N+N := by rw [h.layoutEq]; simp only [layout,row]; omega
  have before : l.base ≤ l.pending+Indexed.GroupStream.size ys := by omega
  have active := h.active.data.active
  have tmp : l.tmp = l.mask+N := rfl
  obtain ⟨u,go,fr,out⟩ := (h.toCall.keep (t := d) rfl).weights.incidentColumn
    (Incidences.adjacency order G) size h.active.data.zero h.active.data.one h.weighed.zero
    h.active.data.tmp (h.active.data.base.trans (congrArg Sum.inl addr))
    h.active.data.src h.active.len rfl (by omega) (by omega) active low (space.trans_lt room)
    h.active.data.head.1 act
  have keep := Frame.saved go
  have read := exec_read (dst := 3) ((keep 0 (by decide)).trans h.active.data.zero)
    ((fr 0 (by omega)).trans h.weights.ncell) (Nat.two_pow_pos w) (decide_eq_true (by omega : N < 2^w))
  let v := u.set 3 (.inl N)
  have flags' : OutputsSlice v.mem l.mask (flags x.vertices W) :=
    flags_keep act (fun i hi => fr i (.inl (by omega)))
  obtain ⟨t,run,res,base,safe⟩ := maskSupply_spec (s := v) (r := r) sub
    ⟨(keep 1 (by decide)).trans h.active.data.one,(keep 2 (by decide)).trans h.active.len⟩
    rfl ((keep 18 (by decide)).trans h.active.data.tmp) (keep 15 (by decide))
    low (space.trans_lt room) flags' out
  have := G.induced_size x.vertices
  have all : ExecWithin w computeSupply s t (42*G.regionSize x.vertices+30) :=
    (start.within.seq (go.seq (read.within.seq run))).mono (by omega)
  refine ⟨t,all,?_,fun j hj => (safe j hj).trans (fr j hj),res⟩
  intro j hj
  simp at hj
  rcases hj with rfl|rfl|rfl
  · exact Frame.saved all 0 (by decide)
  · exact Frame.saved all 1 (by decide)
  exact base.trans ptr.symm

end GraphAlgorithms.Congestion.Network.Traversal
