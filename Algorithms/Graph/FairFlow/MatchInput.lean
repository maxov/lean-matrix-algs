import Algorithms.Graph.FairFlow.SelectSide

/-! Data retained through the preparation of a matching instance.
The weights immediately follow the previous sparse updates. All
subsequent working arrays can be reused between rounds. -/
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

structure MatchInput (G : Network V E) (endAt : ℕ) (ps : List (V → V))
    (l : Layout (Fintype.card V)) (A : Finset V) (i : ℕ) (y : Position V)
    (j : ℕ) (ε : V → Bool) (mem : ℕ → ℕ ⊕ ℝ) : Prop where
  state : represented G endAt ps l A i y mem
  ptr : mem l.header = .inl j
  lo : l.layers ≤ j
  fit : j+A.card+sideSpace A.card ≤ endAt
  weights : OutputsSlice mem j (charges G (last id ps) A)
  keys : OutputsSlice mem l.tmp (column A (projection y.rows ε))

variable {j : ℕ} {ε : V → Bool}

omit [DecidableEq E] in
theorem MatchInput.keep {mem other : ℕ → ℕ ⊕ ℝ}
    (h : MatchInput G endAt ps l A i y j ε mem)
    (same : ∀ u, u < j+A.card → other u = mem u) :
    MatchInput G endAt ps l A i y j ε other := by
  obtain ⟨⟨⟨⟨ls,k,hist,len,addr,eq,data,space⟩⟩,act⟩,ptr,lo,fit,weights,keys⟩ := h
  have kj : k = j := Sum.inl.inj (addr.symm.trans ptr)
  rw [kj] at eq space
  have low : l.tmp+A.card ≤ l.limit := Nat.add_le_add_left (card_le_univ _) _
  have hd : l.header = l.limit+savedRound.length := rfl
  have layer : l.layers = l.header+1 := rfl
  have atPtr := (same l.header (by omega)).trans ptr
  refine ⟨⟨⟨ls,j,hist,len,atPtr,eq,Algebraic.Record.keepSlice data (fun u _ hu => same u (by omega)),
    space⟩,Algebraic.Record.keepSlice act ?_⟩,atPtr,lo,fit,Algebraic.Record.keepSlice weights ?_,
    Algebraic.Record.keepSlice keys ?_⟩
  · intro u _ hu
    rw [flags,column_length] at hu
    have tmp : l.mask+N = l.tmp := rfl
    exact same u (by omega)
  · intro u _ hu
    rw [charges,← column_eq,column_length] at hu
    exact same u hu
  intro u _ hu
  rw [column_length] at hu
  exact same u (by omega)

end GraphAlgorithms.Congestion.Network.Traversal
