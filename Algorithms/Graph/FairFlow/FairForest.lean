import Algorithms.Graph.FairFlow.UseForest
import Algorithms.Graph.Congestion.MatchingRun

/-! The input and the price of a forest call depend only on the
validated flow and the current game. The workspace bound is global. -/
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

def forestSpace (V E : Type) [Fintype V] [Fintype E] (b : ℕ) :=
  65+2^(Extractor.width V E)+2*(forestRate b*(Fintype.card V+2*Fintype.card E))

def useRate (b : ℕ) := 672*forestRate b+129

def gamePayload (G : Network V E) (P : V → V) (A W L : Finset V) (φ : ℝ)
    (S : Finset (V ⊕ Option Bool)) (j : E ⊕ Option Bool × V → ℝ) :=
  let U := W \ leaves S
  let d := G.rootWeight P A
  let f := fun i => 1/(12*φ) * G.starFlow A S j i
  payload (G.induced A) (forestLayout G A) (pathWidth V) (leftMass U L d) (masked (U \ L) d) f

theorem fairForest
    (h : (G.attach A (G.gameSpokes P A W L ε φ) nn).Fair
      (.inr source) (.inr sink) (1+ε) S j)
    (g : G.Input b) (he : 0 ≤ ε) (small : ε ≤ 1) (hp : 0 < φ) (sub : W ⊆ A)
    (pos : 1 ≤ G.regionSize A)
    (zero : s.regs 0 = .inl 0) (one : s.regs 1 = .inl 1)
    (blank : Reserved G q w s.mem)
    (src : OutputsSlice s.mem (p+65+(L₀).scratch) (gamePayload G P A W L φ S j))
    (sep : p+forestSpace V E b ≤ q) (room : q+(L₀).scratch < 2^w)
    (early : dst+3*(N+2*M)+3 ≤ p) :
    ∃ t, ExecWithin w (useForest V E p q dst) s t (useRate b*G.regionSize A) ∧
      OutputsSlice t.mem dst (localCells A (transfersIn G P A W L φ S j)) ∧
      (∀ i ∈ ([0,1,22] : List Reg), t.regs i = s.regs i) ∧
      (∀ i, i < dst ∨ p+forestSpace V E b ≤ i → t.mem i = s.mem i) := by
  have keys := local_of_fair h he small hp sub
  have price := h.forest_price g he small hp sub pos
  obtain ⟨le,hb,hr,_⟩ := h.game_supply he small hp sub
  have count := (h.game_matching he small hp sub).2.2.2.2.2
  have len := count.trans (G.induced_size A)
  have full : G.regionSize A ≤ N+2*M := (G.region_mono (subset_univ A)).trans_eq G.records_total
  have maxCost := Nat.mul_le_mul_left (forestRate b) full
  have enough := Nat.mul_le_mul_right (G.regionSize A) (show 3 ≤ forestRate b by unfold forestRate; omega)
  have bound := count.trans (Nat.add_le_add (card_le_univ _) (card_le_univ _))
  unfold forestSpace at sep ⊢
  obtain ⟨t,go,data,reg,keep⟩ := useForest_spec (p := p) (dst := dst)
    zero one le hb hr price blank src (by omega) room keys bound
    (by change (G.gameTransfers P A W L φ S j).entries.length*3 ≤ _; omega)
    (by change dst+3*(G.gameTransfers P A W L φ S j).entries.length+3 ≤ _; omega)
  refine ⟨t,go.mono ?_,data,reg,fun i hi => keep i (by omega)⟩
  change 672*(forestRate b*G.regionSize A)+39*(G.gameTransfers P A W L φ S j).entries.length+90 ≤ _
  rw [useRate,Nat.add_mul,Nat.mul_assoc]
  omega

end GraphAlgorithms.Congestion.Network.Regional
