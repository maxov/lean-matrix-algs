import Algorithms.Graph.Congestion.Theory.Visits

/-! Costs of the actual weighted splits on a game tape and the local
pruning passes. The scatter instruction count includes clearing a
compact destination vector with one slot for each used label. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset SC Classical MatrixAlgorithms.Order
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  (G : Network V E) (P : V → V) (ps : List (V → V)) (b k : ℕ) (A : Finset V)

def splitCost (s : Position V) (ε : V → Bool) :=
  if G.stopped P A s.active then 0 else
    (splitMeter s.active (masked s.active (G.rootWeight P A))
      (masked s.active (projection s.rows ε))).2

def pruneCost (A : Finset V) (qs : List (V → V)) :=
  (qs.map (fun Q => 4*(A.image Q).card + 11*A.card + 18 + A.card)).sum

def scanCost [FairRoutine V E] (t : Draw V b k) :=
  playCost (G.policy ps b k A) (G.splitCost (last id ps) A) (gameRounds b k) (.start A) t +
    pruneCost A (levels id ps)

/-- Dynamic-forest phases plus cuts of exhausted tree edges. -/
def phaseCost [FairRoutine V E] (s : Position V) (ε : V → Bool) :=
  if G.stopped (last id ps) A s.active then 0 else
    (G.reply (last id ps) A (conductance b) (gameRounds b k) ps
      s.active (projection s.rows ε)).2

def treeCost [FairRoutine V E] (t : Draw V b k) :=
  playCost (G.policy ps b k A) (G.phaseCost ps b k A) (gameRounds b k) (.start A) t

theorem tree_linear [FairRoutine V E] (t : Draw V b k) :
    G.treeCost ps b k A t ≤ (gameRounds b k+1)*(3*G.regionSize A) := by
  let I := fun (_ : ℕ) (_ : Position V) => True
  apply le_trans (b := gameRounds b k * (3*G.regionSize A)) _
    (Nat.mul_le_mul_right _ (Nat.le_succ _))
  apply playCost_le (I := I) (i := 0) (fun _ _ _ _ => trivial) _ trivial
  intro i s _ ε
  unfold phaseCost
  split
  · exact Nat.zero_le _
  unfold reply
  split
  next h =>
    have ub := (answer ps h.1.params.1.le h.1.params.2.1 h.1.hp h.2.1 h.2.2
      (projection s.rows ε)).property.2
    exact ub.trans (by have := G.induced_size A; omega)
  exact Nat.zero_le _

variable {G P A ps b k}

omit [DecidableEq V] in
theorem Input.order_bound (g : G.Input b) (W : Finset V) :
    orderDepth W.card ≤ b := by
  have vol : 4 * Fintype.card V ^ 3 ≤ 2^b := by exact_mod_cast g.size
  by_cases z : W.card = 0
  · simpa [orderDepth,z] using (show 1 ≤ b from g.pos)
  apply (Nat.log2_lt z).mpr
  have := W.card_le_univ.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  omega

omit [DecidableEq V] in
theorem Input.pathWidth_le (g : G.Input b) : pathWidth V ≤ b := by
  have t := g.order_bound univ
  rw [card_univ] at t
  unfold pathWidth
  split
  · exact Nat.zero_le _
  exact t

theorem Input.split_linear {φ T : ℝ} (g : G.Input b) (game : G.Game P A φ T)
    (i : ℕ) (s : Position V) (ok : G.Legal P A φ T i s) (ε : V → Bool) :
    G.splitCost P A s ε ≤ 34*(b+7)*G.regionSize A := by
  unfold splitCost
  split
  · exact Nat.zero_le _
  next h =>
    have pos : 0 < ∑ v ∈ s.active, G.rootWeight P A v := by linarith [game.mass h,game.pos]
    have c := (splitMeter_spec s.active (G.masked_root P A s.active)
      (fun v no => by simp [masked,no]) (by simpa [masked] using pos)
      (masked s.active (projection s.rows ε))).2.2
    apply c.trans
    rw [mul_comm s.active.card]
    exact Nat.mul_le_mul (by have := g.order_bound s.active; omega)
      ((card_le_card ok.subset).trans (by have := G.induced_size A; omega))

omit [Fintype V] [Fintype E] in
theorem pruneCost_le (qs : List (V → V)) (ne : 0 < A.card) :
    pruneCost A qs ≤ qs.length*(34*A.card) := by
  induction qs with
  | nil => simp [pruneCost]
  | cons Q qs ih =>
    simp only [pruneCost,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at ih ⊢
    have : (A.image Q).card ≤ A.card := card_image_le
    omega

theorem Input.scan_linear [FairRoutine V E] (g : G.Input b) (len : ps.length ≤ b)
    (game : G.Game (last id ps) A (conductance b) (gameRounds b k)) (t : Draw V b k) :
    G.scanCost ps b k A t ≤ (gameRounds b k+1)*(34*(b+7)*G.regionSize A) := by
  rw [scanCost,Nat.succ_mul]
  refine Nat.add_le_add (playCost_le ((game.transition ps).stable game)
    (g.split_linear game) game.start t) ?_
  have ne : 0 < A.card := card_pos.mpr (ne_empty_iff_nonempty.mp
    (fun eq => by have := game.pos; simp [eq,weight] at this))
  apply (pruneCost_le _ ne).trans
  rw [levels_length,← mul_assoc,mul_comm (ps.length+1)]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by have := G.induced_size A; omega)

end GraphAlgorithms.Congestion.Network
