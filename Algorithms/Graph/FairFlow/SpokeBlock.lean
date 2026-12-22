import Algorithms.Graph.FairFlow.SpokeRows
import Algorithms.Graph.FairFlow.SelectSide

/-! Use scratch left by the sort for the capacity columns. The selected
side remains available for matching extraction after the fair cut. -/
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

def spokeBlock (b : ℕ) : Block :=
  .seq (.op (.copy 5 22)) <| .seq (.op (.copy 7 6)) <| .seq (.op (.copy 6 23)) <|
  .seq (.op (.alu .wordAdd 4 ![22,2])) (storeSpokes b)

def gameCaps (G : Network V E) (b : ℕ) (P : V → V) (A W L : Finset V) :=
  G.gameSpokes P A W L (tolerance (gameRounds b (confidence b b))) (conductance b)

omit [DecidableEq E] in
theorem spokeBlock_spec {P : V → V} {W L : Finset V} {z : ℕ} (b : ℕ) (sub : L ⊆ W)
    (h : Kernel.Bounds s A.card) (act : s.regs 23 = .inl p)
    (side : s.regs 22 = .inl z) (src : s.regs 6 = .inl r)
    (hp : p+A.card ≤ z) (hr : r+A.card ≤ z) (fit : z+4*A.card < 2^w)
    (active : OutputsSlice s.mem p (flags A W)) (selected : OutputsSlice s.mem z (flags A L))
    (mass : OutputsSlice s.mem r (column A (G.rootWeight P A))) :
    ∃ t, ExecWithin w (spokeBlock b) s t (48*A.card+25) ∧
      (∀ j ∈ ([0,1,22] : List Reg), t.regs j = s.regs j) ∧
      Kernel.Outside s t (z+A.card) (3*A.card) ∧
      SpokeRows A (gameCaps G b P A W L) (z+A.card) t.mem := by
  have openSide := exec_copy (dst := 5) side (by omega : z < 2^w)
  let u := s.set 5 (.inl z)
  have weight := exec_copy (s := u) (a := 6) (dst := 7) (n := r) src (by omega : r < 2^w)
  let v := u.set 7 (.inl r)
  have mask := exec_copy (s := v) (a := 23) (dst := 6) (n := p) act (by omega : p < 2^w)
  let d := v.set 6 (.inl p)
  have out := exec_wordAdd (x := d) (dst := 4) (a := 22) (b := 2) (u := z) (v := A.card)
    side h.len (by omega : z+A.card < 2^w)
  let a := d.set 4 (.inl (z+A.card))
  obtain ⟨t,rows,_,fr,ans⟩ := storeSpokes_spec (s := a) (w := w) (p := p) (q := z) (r := r)
    (z := z+A.card) b sub ⟨h.one,h.len⟩ rfl rfl rfl rfl
    (by omega) le_rfl (by omega) (by omega) active selected mass
  have go : ExecWithin w (spokeBlock b) s t (48*A.card+25) :=
    (openSide.within.seq (weight.within.seq (mask.within.seq (out.within.seq rows)))).mono
      (by omega)
  exact ⟨t,go,Frame.savedList go _ (by rfl),fr,ans⟩

end GraphAlgorithms.Congestion.Network.Traversal
