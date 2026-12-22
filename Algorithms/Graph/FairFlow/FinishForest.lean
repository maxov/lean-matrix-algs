import Algorithms.Graph.FairFlow.FairForest
import Algorithms.Graph.Congestion.EngineSeal

/-! The three scans leave their last cursors in registers 20, 21
and 4. Complete the header, run extraction and write the local matrix. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open Traversal Extractor Finset RAMLib.Sequence
open MatrixAlgorithms MatrixAlgorithms.Kernel RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Network V E} {A : Finset V} {p q dst w b n : ℕ} {s : D}
local notation "N" => Fintype.card V
local notation "M" => Fintype.card E
local notation "B" => pathWidth V
local notation "W₀" => Extractor.width V E
local notation "L₀" => initialLayout V E
local notation "L₁" => forestLayout G A
variable {W L : Finset V} {P : V → V} {φ ε : ℝ}
    {S : Finset (V ⊕ Option Bool)} {j : E ⊕ Option Bool × V → ℝ}
    {nn : ∀ i v, v ∈ A → 0 ≤ G.gameSpokes P A W L ε φ i v}

def Written (G : Network V E) (l : LayoutData V E) (bals targets : V → ℝ) (f : E → ℝ)
    (p : ℕ) (s : D) :=
  let ends := offsets G l bals targets f
  s.regs 20 = .inl (p+ends 0) ∧ s.regs 21 = .inl (p+ends 1) ∧ s.regs 4 = .inl (p+ends 2) ∧
    OutputsSlice s.mem (p+l.scratch+17) (recordsIn G l bals targets f)

def GameRecords (G : Network V E) (P : V → V) (A W L : Finset V) (φ : ℝ)
    (S : Finset (V ⊕ Option Bool)) (j : E ⊕ Option Bool × V → ℝ) (p : ℕ) (s : D) :=
  let U := W \ leaves S
  let d := G.rootWeight P A
  let f := fun i => 1/(12*φ) * G.starFlow A S j i
  Written (G.induced A) (forestLayout G A) (leftMass U L d) (masked (U \ L) d) f (p+65) s

def finishForest (V E : Type) [Fintype V] [Fintype E] (p q dst : ℕ) : Block :=
  .seq (sealInput (p+65) (initialLayout V E) (pathWidth V)) (useForest V E p q dst)

theorem finishForest_spec
    (h : (G.attach A (G.gameSpokes P A W L ε φ) nn).Fair
      (.inr source) (.inr sink) (1+ε) S j)
    (g : G.Input b) (he : 0 ≤ ε) (small : ε ≤ 1) (hp : 0 < φ) (sub : W ⊆ A)
    (pos : 1 ≤ G.regionSize A)
    (zero : s.regs 0 = .inl 0) (one : s.regs 1 = .inl 1)
    (blank : Reserved G q w s.mem)
    (src : GameRecords G P A W L φ S j p s)
    (sep : p+forestSpace V E b ≤ q) (room : q+(L₀).scratch < 2^w)
    (early : dst+3*(N+2*M)+3 ≤ p) :
    ∃ t, ExecWithin w (finishForest V E p q dst) s t (73+useRate b*G.regionSize A) ∧
      OutputsSlice t.mem dst (localCells A (transfersIn G P A W L φ S j)) ∧
      (∀ i ∈ ([0,1,22] : List Reg), t.regs i = s.regs i) ∧
      (∀ i, i < dst ∨ p+forestSpace V E b ≤ i → t.mem i = s.mem i) := by
  obtain ⟨e,v,u,buf⟩ := src
  have low : p+65+2^W₀ ≤ p+forestSpace V E b := by unfold forestSpace; omega
  obtain ⟨d,start,payload,regs,keep⟩ := sealInput_spec (p := p+65) one e v u buf
    (by omega : p+65+2^W₀ < 2^w)
  have fit : (L₀).scratch+17 < 2^W₀ := by
    have sp := Extractor.space (Fintype.equivFin V).toEmbedding (Fintype.equivFin E).toEmbedding
    have bd := Extractor.room (Fintype.equivFin V).toEmbedding (Fintype.equivFin E).toEmbedding
    have := sp.work
    have := sp.cuts
    dsimp only at bd
    unfold initialLayout
    omega
  have saved (i) (hi : i < dst ∨ p+forestSpace V E b ≤ i) : d.mem i = s.mem i :=
    keep i (by change i < p+65+(L₀).scratch ∨ p+65+(L₀).scratch+17 ≤ i; omega)
  have empty := (reserveForest_spec (G := G) room).stable _ d.mem blank
    (fun i hi => saved i (by omega))
  obtain ⟨t,go,out,reg,safe⟩ := fairForest h g he small hp sub pos
    ((regs 0 (by decide)).trans zero) ((regs 1 (by decide)).trans one)
    empty payload sep room early
  refine ⟨t,start.seq go,out,?_,fun i hi => (safe i hi).trans (saved i hi)⟩
  intro i hi
  exact (reg i hi).trans (regs i (by simp at hi; rcases hi with rfl|rfl|rfl <;> decide))

end GraphAlgorithms.Congestion.Network.Regional
