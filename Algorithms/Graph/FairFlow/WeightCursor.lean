import Algorithms.Graph.FairFlow.RoundWorkspace

/-! Recover pointers for the current region from the end of the matrix
chain. The caller keeps its root weights before the save area. -/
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

def weightCursor : Block :=
  .seq (.op (.alu .wordAdd 22 ![18,3])) <| .seq (.op (.const 6 (.word savedRound.length))) <|
  .seq (loadAt 6 9 22 6) <| .seq (.op (.alu .wordAdd 22 ![6,2]))
    (.op (.alu .wordSub 23 ![18,3]))

theorem RoundFrame.cursor (h : live i s) (atPtr : s.mem l.header = .inl r)
    (lo : l.layers ≤ r) (space : r+x.vertices.card ≤ endAt) :
    ∃ t, Exec w weightCursor s t 6 ∧ live i t ∧ t.regs 6 = .inl r ∧
      t.regs 22 = .inl (r+x.vertices.card) ∧ t.regs 23 = .inl l.mask ∧ t.mem = s.mem := by
  have fit := space.trans_lt h.room
  have hd : l.header = l.limit+savedRound.length := rfl
  have layer : l.layers = l.header+1 := rfl
  have tmp : l.tmp = l.mask+N := rfl
  have lim : l.limit = l.tmp+N := rfl
  have add := exec_wordAdd (dst := 22) h.active.data.tmp h.size (by omega : l.limit < 2^w)
  let u := s.set 22 (.inl l.limit)
  have size := exec_word (s := u) (dst := 6) (by omega : savedRound.length < 2^w)
  let d := u.set 6 (.inl savedRound.length)
  have read := exec_loadWordAt (s := d) (dst := 6) (tmp := 9) (base := 22) (index := 6)
    (a := l.limit) (i := savedRound.length) rfl rfl (by omega : l.header < 2^w)
    (by omega : r < 2^w) atPtr
  let v := (d.set 9 (.inl l.header)).set 6 (.inl r)
  have next := exec_wordAdd (x := v) (dst := 22) (a := 6) (b := 2) (u := r)
    (v := x.vertices.card) rfl h.active.len fit
  have sub := exec_wordSub (s := v.set 22 (.inl (r+x.vertices.card))) (dst := 23)
    (a := 18) (b := 3) (i := l.tmp) (j := N) h.active.data.tmp h.size
    (by omega : l.tmp < 2^w) (by omega)
  rw [show l.tmp-N = l.mask by omega] at sub
  have go := add.seq (size.seq (read.seq (next.seq sub)))
  exact ⟨_,go,h.recover go.within rfl (by rfl) (fun _ _ => rfl),rfl,rfl,rfl,rfl⟩

end GraphAlgorithms.Congestion.Network.Traversal
