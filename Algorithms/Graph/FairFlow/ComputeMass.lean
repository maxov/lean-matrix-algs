import Algorithms.Graph.FairFlow.ActiveMass
import Algorithms.Machine.Algebraic.Winner

/-! Compute current mass in the workspace following the last stored
operator. The weight column remains available for the weighted split. -/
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
variable {W : Finset V}

def massRegs : List Reg := [2,3,4,5,7,8,11,15,20,21]

def restorePointers : Block :=
  .seq (.op (.load 3 0)) <| .seq (.op (.alu .wordAdd 22 ![18,3])) <|
  .seq (.op (.const 9 (.word massRegs.length))) (.op (.alu .wordAdd 22 ![22,9]))

def computeMass : Block :=
  .seq (.op (.load 15 22)) <| .seq weightColumn <| .seq restorePointers <|
  .seq activeMass (.op (.copy 10 11))

omit [DecidableEq V] in
theorem restorePointers_spec (zero : s.regs 0 = .inl 0) (size : s.mem 0 = .inl N)
    (tmp : s.regs 18 = .inl l.tmp) (fit : l.header < 2^w) :
    ∃ t, Exec w restorePointers s t 4 ∧ t.regs 3 = .inl N ∧ t.regs 22 = .inl l.header ∧
      t.mem = s.mem := by
  have eq : l.header = l.tmp+N+massRegs.length := rfl
  unfold restorePointers
  exact ⟨_,thenDo 3 (exec_read zero size (Nat.two_pow_pos w) (decide_eq_true (by omega : N < 2^w))) <|
    thenDo 2 (exec_wordAdd (u := l.tmp) (v := N) (by exact tmp) rfl (by omega)) <|
    thenDo 1 (exec_word (n := massRegs.length) (by omega))
      (exec_wordAdd (u := l.tmp+N) (v := massRegs.length) rfl rfl fit),rfl,rfl,rfl⟩

theorem Call.label (h : Call G order q a w endAt ps l x s) :
    OutputsSlice s.mem (top+N+ps.length*N) (Refinement.row enumV (last id ps)) := by
  have rows := h.rows
  rw [List.flatMap_cons] at rows
  obtain ⟨first,tail⟩ := splitCells rows
  rw [Refinement.row_length] at tail
  exact previous_row first tail

theorem computeMass_spec (h : live i s) (sp : s.regs 22 = .inl l.header)
    (sub : W ⊆ x.vertices) (ptr : s.mem l.header = .inl r) (lo : l.layers ≤ r)
    (space : r+x.vertices.card ≤ endAt) (mask : OutputsSlice s.mem l.mask (flags x.vertices W)) :
    ∃ t, ExecWithin w computeMass s t (38*G.regionSize x.vertices+31) ∧
      t.regs 10 = .inr (∑ v ∈ W, G.rootWeight (last id ps) x.vertices v) ∧
      t.regs 22 = .inl l.header ∧
      OutputsSlice t.mem r (charges G (last id ps) x.vertices) ∧
      Kernel.Outside s t r x.vertices.card := by
  have lim := h.room
  have hd : l.limit ≤ l.header := Nat.le_add_right ..
  have next : l.layers = l.header+1 := rfl
  have le := h.toCall.bounds.2.2.2.bounds
  have low := h.weights.lower
  have read := exec_read (dst := 15) sp ptr (by omega : l.header < 2^w)
    (decide_eq_true (by omega : r < 2^w))
  let d := s.set 15 (.inl r)
  let row := top+N+ps.length*N
  have addr : l.base = row+N+N := by rw [h.layoutEq]; simp only [layout,row]; omega
  have start : l.base ≤ l.pending+Indexed.GroupStream.size ys := by omega
  have stop := h.active.data.active
  obtain ⟨u,col,fr,data⟩ := (h.toCall.keep (t := d) rfl).weights.column
    (Incidences.adjacency order G) h.active.data.zero h.active.data.one (h.active.data.base.trans (congrArg Sum.inl addr))
    h.active.data.src h.active.len rfl (by omega) (by omega) (by omega)
    (space.trans_lt lim) h.toCall.label h.active.data.head.1
  obtain ⟨v,reload,sz,back,mem⟩ := restorePointers_spec
    ((Frame.saved col 0 (by decide)).trans h.active.data.zero)
    ((fr 0 (by omega)).trans h.weights.ncell)
    ((Frame.saved col 18 (by decide)).trans h.active.data.tmp) (by omega : l.header < 2^w)
  have pre := read.within.seq (col.seq reload.within)
  have slot : v.regs 15 = .inl r := (Frame.saved reload.within 15 (by decide)).trans
    ((Frame.saved col 15 (by decide)).trans rfl)
  have flags' : OutputsSlice v.mem l.mask (flags x.vertices W) := by
    rw [mem]
    apply Algebraic.Record.keepSlice mask
    intro j _ hj
    rw [flags,column_length] at hj
    have := card_le_univ x.vertices
    have tmp : l.tmp = l.mask+N := rfl
    exact fr _ (by omega)
  obtain ⟨z,dot,amount,eq⟩ := activeMass_spec (G := G) (P := last id ps) sub
    ((Frame.saved pre 1 (by rfl)).trans h.active.data.one)
    ((Frame.saved pre 2 (by rfl)).trans h.active.len) sz slot
    ((Frame.saved pre 18 (by rfl)).trans h.active.data.tmp) (by omega)
    (space.trans_lt lim) flags' (by rw [mem]; exact data)
  have copy := exec_realCopy (b := 10) (w := w) amount
  have := G.induced_size x.vertices
  refine ⟨_,(read.within.seq (col.seq (reload.within.seq (dot.seq copy.within)))).mono (by omega),
    rfl,(Frame.saved dot 22 (by decide)).trans back,?_,?_⟩
  · change OutputsSlice z.mem _ _
    rwa [eq,mem]
  exact fun j hj => (congrFun (eq.trans mem) j).trans (fr j hj)

end GraphAlgorithms.Congestion.Network.Traversal
