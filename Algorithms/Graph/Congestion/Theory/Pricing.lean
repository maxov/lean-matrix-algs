import Algorithms.Graph.Congestion.Theory.Meter

/-! Price the fair calls with their actual prefix, active instance,
star capacities and requested factor. The client owes a bound only
on inputs equipped with an approximator, at the indicated accuracy. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset Classical SC
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  (G : Network V E) (ps : List (V → V)) (b k : ℕ) (A : Finset V)

/-- Work reported by the client for a fair call on this fixed graph. -/
abbrev FairFee (V : Type) := List (V → V) → Finset V → (Option Bool → V → ℝ) → ℝ → ℕ

variable (fee : FairFee V)

def Priced (F : ℕ) : Prop :=
  ∀ (qs : List (V → V)) (U : Finset V) (c : Option Bool → V → ℝ) nn N δ,
    G.Ready U c nn qs (oracleQuality b k) N →
    qs.length ≤ b → qs.length+1 ≤ N → N ≤ (b+4)*G.regionSize univ+3 →
    tolerance (gameRounds b k) ≤ δ → δ ≤ 1 → fee qs U c (1+δ) ≤ F*N

def gameFee (s : Position V) (ε : V → Bool) :=
  let P := last id ps
  let W := s.active
  if G.stopped P A W then 0 else
    let p := masked W (projection s.rows ε)
    let L := (splitMeter W (masked W (G.rootWeight P A)) p).1.2
    let δ := tolerance (gameRounds b k)
    fee ps A (G.gameSpokes P A W L δ (conductance b)) (1+δ)

variable [FairRoutine V E]

def oracleCost (t : Draw V b k) :=
  let R := G.sample ps b k A t
  let T := G.pruned ps b A R
  let φ := conductance b
  let c := G.trimSpokes (last id ps) A T (1/(4*2)) φ (φ/16)
  playCost (G.policy ps b k A) (G.gameFee ps b k A fee) (gameRounds b k) (.start A) t +
    fee ps (A \ T) c (3/2)

variable {G ps b k A fee} {F : ℕ}

theorem Equipped.oracleCost_le (h : G.Equipped b k ps A) (g : G.Input b)
    (len : ps.length ≤ b) (price : G.Priced b k fee F) (t : Draw V b k) :
    G.oracleCost ps b k A fee t ≤ (gameRounds b k+1)*(F*((b+4)*G.regionSize A+3)) := by
  have game : G.Game (last id ps) A (conductance b) (gameRounds b k) :=
    ⟨h.1,(parameters g.pos k).1,by exact_mod_cast gameRounds_ge g.pos k⟩
  have small := game.params.2.1
  have size : (b+4)*G.regionSize A+3 ≤ (b+4)*G.regionSize univ+3 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (G.region_mono (subset_univ A))) _
  have ne : A ≠ ∅ := by
    have pos := h.1
    intro e
    simp [e,weight] at pos
  have reg : 1 ≤ G.regionSize A := by
    have := card_pos.mpr (ne_empty_iff_nonempty.mp ne)
    rw [region_size]
    omega
  have rows : ps.length+1 ≤ (b+4)*G.regionSize A+3 := by
    have := Nat.le_mul_of_pos_right (b+4) reg
    omega
  rw [oracleCost,Nat.succ_mul]
  apply Nat.add_le_add
  · apply playCost_le (I := fun _ _ => True) (i := 0) (fun _ _ _ _ => trivial) _ trivial
    intro _ s _ ε
    unfold gameFee
    dsimp only
    split
    · exact Nat.zero_le _
    let W := s.active
    let p := masked W (projection s.rows ε)
    let L := (splitMeter W (masked W (G.rootWeight (last id ps) A)) p).1.2
    obtain ⟨nn,ready⟩ := h.2.1 W L
    exact price _ _ _ nn _ _ ready len rows size le_rfl (small.trans (by norm_num))
  obtain ⟨nn,ready⟩ := h.2.2 (G.sample ps b k A t)
  rw [show (3:ℝ)/2 = 1+1/2 by norm_num]
  exact price _ _ _ nn _ _ ready len rows size (small.trans (by norm_num)) (by norm_num)

end GraphAlgorithms.Congestion.Network
