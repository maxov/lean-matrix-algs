import Algorithms.Foundations.Probability.Trajectory
import Algorithms.Graph.Congestion.Theory.Scans

/-! Indexed preferred-path splices on the same
matching runs as the projection controller. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset SC Classical
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [FairRoutine V E]
  (G : Network V E) (P : V → V) (A : Finset V) (φ T : ℝ) (ps : List (V → V))

def replyEdits (W : Finset V) (p : V → ℝ) :=
  if h : G.Game P A φ T ∧ W ⊆ A ∧ 0 < ∑ v ∈ W, G.rootWeight P A v then
    let ε := tolerance T
    let L := (splitMeter W (masked W (G.rootWeight P A)) (masked W p)).1.2
    let fair := FairRoutine.solve G ps A (G.gameSpokes P A W L ε φ)
      (G.game_nonneg P A W L h.1.params.1.le h.1.hp.le)
      (1+ε) (by linarith [h.1.params.1]) (by linarith [h.1.params.2.1])
    G.gameEdits P A W L φ fair.val.1 fair.val.2
  else 0

theorem reply_edits {w : ℕ} (size : Fintype.card V < 2^w) (W : Finset V) (p : V → ℝ) :
    G.replyEdits P A φ T ps W p ≤ 4 * (G.reply P A φ T ps W p).2 * (1+3*w) := by
  unfold replyEdits reply
  split
  next h =>
    let ε := tolerance T
    let L := (splitMeter W (masked W (G.rootWeight P A)) (masked W p)).1.2
    let fair := FairRoutine.solve G ps A (G.gameSpokes P A W L ε φ)
      (G.game_nonneg P A W L h.1.params.1.le h.1.hp.le)
      (1+ε) (by linarith [h.1.params.1]) (by linarith [h.1.params.2.1])
    exact (fair.property.game_matching h.1.params.1.le
      (h.1.params.2.1.trans (by norm_num)) h.1.hp h.2.1).2.2.2.2.1 w size
  exact Nat.zero_le _

variable (b k : ℕ)

def editRate := 4*(1+3*b)

def treeEdits (t : Draw V b k) :=
  let phase := fun (s : Position V) (ε : V → Bool) =>
    if G.stopped (last id ps) A s.active then 0 else
      G.replyEdits (last id ps) A (conductance b) (gameRounds b k) ps
        s.active (projection s.rows ε)
  playCost (G.policy ps b k A) phase (gameRounds b k) (.start A) t

theorem Input.treeEdits {G : Network V E} {b : ℕ} (g : G.Input b) (t : Draw V b k) :
    G.treeEdits A ps b k t ≤ editRate b * G.treeCost ps b k A t := by
  have size : Fintype.card V < 2^b := by
    have le : 4*Fintype.card V^3 ≤ 2^b := by exact_mod_cast g.size
    have := Nat.le_self_pow (by decide : 3 ≠ 0) (Fintype.card V)
    have := Nat.one_le_pow b 2 (by decide)
    omega
  apply playCost_scale
  intro s ε
  unfold phaseCost
  split
  · exact Nat.zero_le _
  rw [editRate,mul_right_comm]
  exact G.reply_edits _ _ _ _ _ size _ _

end GraphAlgorithms.Congestion.Network
