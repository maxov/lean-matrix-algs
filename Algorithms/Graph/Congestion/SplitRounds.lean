import Algorithms.Foundations.Probability.Trajectory
import Algorithms.Graph.Congestion.Theory.Meter
import Algorithms.Graph.Congestion.Prune

/-! Charge a tournament split through halt for each non-stopped projection.
One pruning program tests every level after the last round. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset Classical SC MatrixAlgorithms.Tournament
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  (G : Network V E) (ps : List (V → V)) (A : Finset V) (w : ℕ)

def SplitRound (s : Position V) (ε : V → Bool) (j : ℕ) :=
  if G.stopped (last id ps) A s.active then j = 0 else
    SplitRun s.active (masked s.active (G.rootWeight (last id ps) A))
      (masked s.active (projection s.rows ε)) w j

variable [FairRoutine V E] (b k : ℕ)

def ScanRun (t : Draw V b k) (cost : ℕ) :=
  ∃ j, Charged (G.policy ps b k A) (G.SplitRound ps A w) (gameRounds b k) (.start A) t j ∧
    ∃ p, G.PruneRun ps b A (G.sample ps b k A t) p ∧ cost = j+p

variable {G ps A w b k}

omit [FairRoutine V E] in
theorem Input.split_time (g : G.Input b) {W : Finset V} (sub : W ⊆ A) (ne : 0 < W.card) :
    splitTime W.card ≤ 21*(b+7)*G.regionSize A := by
  have bd : W.card ≤ G.regionSize A := (card_le_card sub).trans (by have := G.induced_size A; omega)
  have log : Nat.log 2 W.card ≤ b := by
    have vol : 4*Fintype.card V^3 ≤ 2^b := by exact_mod_cast g.size
    have := W.card_le_univ.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
    exact (Nat.log_lt_of_lt_pow ne.ne' (by omega : W.card < 2^b)).le
  have prod := Nat.mul_le_mul_left W.card log
  apply le_trans _ (Nat.mul_le_mul_left _ bd)
  unfold splitTime
  rw [mul_assoc 21, add_mul, mul_comm b W.card]
  omega

private theorem scan_bound {T b n : ℕ} (rounds : 2 ≤ T) (pos : 0 < n) :
    T*(21*(b+7)*n) + ((b+1)*(50*n)+14) ≤ (T+1)*(34*(b+7)*n) := by
  nlinarith [Nat.mul_le_mul_right ((b+7)*n) rounds]

theorem Input.scan_run (g : G.Input b) (len : ps.length ≤ b)
    (game : G.Game (last id ps) A (conductance b) (gameRounds b k))
    (wide : 8 ≤ w) (room : 6*A.card+3 < 2^w) (t : Draw V b k) :
    ∃ cost, G.ScanRun ps A w b k t cost ∧
      cost ≤ (gameRounds b k+1)*(34*(b+7)*G.regionSize A) := by
  let I := G.Legal (last id ps) A (conductance b) (gameRounds b k)
  have next : ∀ i s, I i s → ∀ a, I (i+1) (G.policy ps b k A s a) ∧
      ∃ j, G.SplitRound ps A w s a j ∧ j ≤ 21*(b+7)*G.regionSize A := by
    intro i s legal a
    refine ⟨(game.transition ps).stable game i s legal a,?_⟩
    by_cases stop : G.stopped (last id ps) A s.active
    · exact ⟨0,by simp [SplitRound,stop], Nat.zero_le _⟩
    have sub := Legal.subset legal
    have size := card_le_card sub
    have pos : 0 < ∑ v ∈ s.active, G.rootWeight (last id ps) A v := by
      linarith [game.mass stop,game.pos]
    have nonempty : 0 < s.active.card := card_pos.mpr (ne_empty_iff_nonempty.mp
      (fun zero => by simp [zero] at pos))
    obtain ⟨j,run,le⟩ := split_run (W := s.active)
      (d := masked s.active (G.rootWeight (last id ps) A)) wide (by omega)
      (fun v _ => G.masked_root _ _ _ _) (by simpa [masked] using pos)
      (masked s.active (projection s.rows a))
    exact ⟨j,by rwa [SplitRound,ite_eq_right stop],le.trans (g.split_time sub nonempty)⟩
  obtain ⟨j,run,le⟩ := charged_le (I := I) next game.start t
  have ne : 0 < A.card := card_pos.mpr (ne_empty_iff_nonempty.mp
    (fun eq => by have := game.pos; simp [eq,weight] at this))
  obtain ⟨p,pass,bound⟩ := g.prune_run (G.sample ps b k A t) len ne
  exact ⟨_,⟨j,run,p,pass,rfl⟩,(Nat.add_le_add le bound).trans
    (scan_bound (gameRounds_ge g.pos k) (by have := G.induced_size A; omega))⟩

end GraphAlgorithms.Congestion.Network
