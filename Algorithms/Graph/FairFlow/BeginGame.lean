import Algorithms.Graph.FairFlow.ProjectionCall
import Algorithms.Graph.FairFlow.MatchRegion
import Algorithms.Machine.Algebraic.Allocation

/-! Initialize the game state. The compact active column starts with
all ones. The first free matrix address is also the empty chain's end. -/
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

def flags (A W : Finset V) := column A (fun v => if v ∈ W then 1 else 0)

def represented (G : Network V E) (endAt : ℕ) : GameMemory V :=
  fun _ l A i y mem =>
    StoredLayers G l A y i endAt mem ∧ OutputsSlice mem l.mask (flags A y.active)

def emptyLayers : Block :=
  .seq (.op (.alu .wordAdd 22 ![18,3])) <| .seq (.op (.const 6 (.word savedRound.length))) <|
  .seq (.op (.alu .wordAdd 10 ![22,6])) <| .seq (.op (.alu .wordAdd 10 ![10,1]))
    (storeAt 10 9 22 6)

theorem emptyLayers_spec (h : live 0 s) (fit : l.layers < 2^w) :
    ∃ t, Exec w emptyLayers s t 6 ∧ t.mem l.header = .inl l.layers ∧
      ∀ j, j ≠ l.header → t.mem j = s.mem j := by
  have hd : l.header = l.limit+savedRound.length := rfl
  have next : l.layers = l.header+1 := rfl
  have init := exec_wordAdd (dst := 22) h.active.data.tmp h.size (by omega : l.limit < 2^w)
  let d := s.set 22 (.inl l.limit)
  have size := exec_word (s := d) (dst := 6) (by omega : savedRound.length < 2^w)
  let e := d.set 6 (.inl savedRound.length)
  have head := exec_wordAdd (x := e) (dst := 10) (a := 22) (b := 6) (u := l.limit)
    (v := savedRound.length) rfl rfl (by omega : l.header < 2^w)
  have inc := exec_wordAdd (x := e.set 10 (.inl l.header)) (dst := 10) (a := 10) (b := 1)
    (u := l.header) (v := 1) rfl h.active.data.one fit
  have store := exec_storeWordAt (s := (e.set 10 (.inl l.header)).set 10 (.inl l.layers))
    (src := 10) (tmp := 9) (base := 22) (index := 6) (a := l.limit) (i := savedRound.length)
    rfl rfl (by omega : l.header < 2^w) (by decide) rfl fit
  exact ⟨_,init.seq (size.seq (head.seq (inc.seq store))),Function.update_self ..,
    fun j hj => Function.update_of_ne hj _ _⟩

def beginGame : Block :=
  .seq emptyLayers <| .seq (.op (.alu .wordSub 6 ![18,3])) <|
  .seq (.op (.const 10 (.rational 1))) (alloc 6 2 9 1 10)

theorem RoundFrame.beginGame_spec (h : live 0 s) (size : l.layers+x.vertices.card ≤ endAt) :
    ∃ t, ExecWithin w beginGame s t (11*G.regionCharge b K x) ∧ live 0 t ∧
      represented G endAt ps l x.vertices 0 (.start x.vertices) t.mem ∧ Preserved l endAt s t := by
  have bound := h.toCall.bounds.2.2.2.bounds
  have limit := h.room
  have hd : l.header = l.limit+savedRound.length := rfl
  have next : l.layers = l.header+1 := rfl
  have tmp : l.tmp = l.mask+N := rfl
  have count := card_le_univ x.vertices
  obtain ⟨d,start,empty,mem⟩ := emptyLayers_spec h (by omega)
  have offset := exec_wordSub (w := w) (dst := 6)
    ((Frame.saved start.within 18 (by decide)).trans h.active.data.tmp)
    ((Frame.saved start.within 3 (by decide)).trans h.size) (by omega) (by omega)
  rw [show l.tmp-N=l.mask by omega] at offset
  have val := exec_rational (s := d.set 6 (.inl l.mask)) (dst := 10) w 1
  rw [Rat.cast_one] at val
  let u := (d.set 6 (.inl l.mask)).set 10 (.inr 1)
  obtain ⟨t,fill,_,_,_,out,safe⟩ := alloc_spec (s := u) (ptr := 6) (len := 2)
    (limit := 9) (one := 1) (value := 10) (base := l.mask) (v := .inr 1) rfl
    ((Frame.saved start.within 2 (by decide)).trans h.active.len)
    ((Frame.saved start.within 1 (by decide)).trans h.active.data.one) rfl
    (by omega : l.mask+x.vertices.card < 2^w) rfl (by decide) (by decide) (by decide)
  have go : ExecWithin w beginGame s t (11*G.regionCharge b K x) :=
    (start.seq (offset.seq (val.seq fill))).within.mono (by
      have := G.induced_size x.vertices
      unfold regionCharge
      omega)
  have same (j) (hj : j < l.mask ∨ endAt ≤ j) : t.mem j = s.mem j :=
    (safe.mem j (by simp; omega)).trans (mem j (by omega))
  have stay := h.recover go (List.map_eq_map_iff.mpr (Frame.savedList go _ (by decide)))
    (by decide) (fun j hj => same j (.inl hj))
  refine ⟨t,go,stay,⟨⟨[],l.layers,?_,le_rfl,?_,rfl,by simp [COO.Chain.cells,OutputsSlice],size⟩,?_⟩,
    fun j hj => same j (by omega)⟩
  · intro ε
    simp [Position.start,projection_initial]
  · exact (safe.mem _ (by simp; omega)).trans empty
  intro j hj
  have key : j < Fintype.card ↥x.vertices := by simpa [flags,column] using hj
  simpa [flags,column,Position.start] using out j (by simpa using key)

end GraphAlgorithms.Congestion.Network.Traversal
