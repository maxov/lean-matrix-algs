import Algorithms.Graph.FairFlow.PlayLayers

/-! Append one sparse update to a live projection history. The producer
can overwrite the weight array immediately after the old history.
Only the final pointer update touches the history header. -/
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
variable {y' : Position V} {j : ℕ}

def Advances (A : Finset V) (y y' : Position V) {k : ℕ} (op : Layer A.card k) :=
  ∀ ε, COO.pack A (projection y'.rows ε) = Layer.eval (COO.pack A (projection y.rows ε)) op

def LayerOutput (G : Network V E) (l : Layout (Fintype.card V)) (A : Finset V)
    (y y' : Position V) (j endAt : ℕ) (s : D) :=
  OutputsSlice s.mem l.mask (flags A y'.active) ∧
    ∃ op : Layer A.card (G.entryLimit A), Advances A y y' op ∧
      let record := COO.Chain.record (operator A) op
      OutputsSlice s.mem j record ∧ s.regs 6 = .inl (j+record.length) ∧
      j+record.length+A.card ≤ endAt

def closeLayer : Block :=
  .seq (.op (.alu .wordAdd 22 ![18,3])) <| .seq (.op (.const 10 (.word savedRound.length)))
    (storeAt 6 9 22 10)

theorem RoundFrame.closeLayer (h : live i s) (low : l.layers ≤ r) (room : r ≤ endAt)
    (ptr : s.regs 6 = .inl r) :
    ∃ t, Exec w Traversal.closeLayer s t 4 ∧ live i t ∧ t.mem l.header = .inl r ∧
      ∀ j, j ≠ l.header → t.mem j = s.mem j := by
  have hd : l.header = l.limit+savedRound.length := rfl
  have next : l.layers = l.header+1 := rfl
  have fit := room.trans_lt h.room
  have init := exec_wordAdd (dst := 22) h.active.data.tmp h.size (by omega : l.limit < 2^w)
  let d := s.set 22 (.inl l.limit)
  have len := exec_word (s := d) (dst := 10) (by omega : savedRound.length < 2^w)
  let u := d.set 10 (.inl savedRound.length)
  have store := exec_storeWordAt (s := u) (src := 6) (tmp := 9) (base := 22) (index := 10)
    (a := l.limit) (i := savedRound.length) (j := r) rfl rfl
    (by omega : l.header < 2^w) (by decide) ptr fit
  have go := init.seq (len.seq store)
  have le := h.toCall.bounds.2.2.2.bounds
  exact ⟨_,go,h.recover go.within rfl (by rfl)
    (fun j hj => Function.update_of_ne (by change j ≠ l.header; omega) _ _),
    Function.update_self ..,fun j hj => Function.update_of_ne hj _ _⟩

theorem StoredLayers.append {u : D}
    (stored : StoredLayers G l x.vertices y i endAt s.mem)
    (addr : s.mem l.header = .inl j)
    (h : live i u) (out : LayerOutput G l x.vertices y y' j endAt u)
    (old : ∀ k, l.layers ≤ k → k < j → u.mem k = s.mem k) :
    ∃ t, Exec w closeLayer u t 4 ∧ live i t ∧
      represented G endAt ps l x.vertices (i+1) y' t.mem ∧ Preserved l endAt u t := by
  obtain ⟨ls,k,hist,len,ptr,eq,data,_⟩ := stored.stored
  have kj : k = j := Sum.inl.inj (ptr.symm.trans addr)
  rw [kj] at eq
  obtain ⟨flags',op,step,block,next,room⟩ := out
  let record := COO.Chain.record (operator x.vertices) op
  obtain ⟨t,run,fr,hd,keep⟩ := h.closeLayer (by omega) (by omega) next
  have le := h.toCall.bounds.2.2.2.bounds
  have start : l.layers = l.header+1 := rfl
  have base : l.header = l.limit+savedRound.length := rfl
  refine ⟨t,run,fr,⟨⟨ls++[op],j+record.length,?_,by simpa,hd,?_,?_,room⟩,
    flags_keep flags' (fun j hj => keep j (by omega))⟩,fun j hj => keep j (by omega)⟩
  · intro ε
    rw [step,hist,List.foldl_append,List.foldl_cons,List.foldl_nil]
  · rw [COO.Chain.cells,List.flatMap_append,List.flatMap_singleton,List.length_append,← Nat.add_assoc]
    exact congrArg (· + record.length) eq
  rw [COO.Chain.cells,List.flatMap_append,List.flatMap_singleton]
  apply joinSlices
  · apply Algebraic.Record.keepSlice data
    exact fun k lo hi => (keep k (by omega)).trans (old k lo (hi.trans_eq eq))
  rw [show l.layers+(ls.flatMap (COO.Chain.record (operator x.vertices))).length = j from eq]
  exact Algebraic.Record.keepSlice block (fun k lo _ => keep k (by omega))

end GraphAlgorithms.Congestion.Network.Traversal
