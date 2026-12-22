import Algorithms.Foundations.Probability.Risk
import Algorithms.Graph.Congestion.Theory.Select

/-! A finite-tape version of the recursion. Each call uses the
current depth's tape. Its children use the remaining tapes. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset SC Classical
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [FairRoutine V E]
  (G : Network V E) (P : V → V) (ps : List (V → V)) (b c : ℕ)

abbrev Draw (V : Type) (b c : ℕ) := Fin (gameRounds b c) → V → Bool

/-- Select the entire local strategy before observing a tape. -/
def policy (A : Finset V) : Position V → (V → Bool) → Position V :=
  G.transition (last id ps) A (conductance b) (gameRounds b c) ps

def sample (A : Finset V) (t : Draw V b c) :=
  A \ (play (G.policy ps b c A) (gameRounds b c) (.start A) t).active

/-- The right side is finalized only if it fails the shrink test.
If both branches shrink the recursive case is always safe. -/
def assemble (A B : Finset V) (child : Finset V → (V → V) × List (Finset V)) :=
  if G.reduced P A (A \ B) 2 then
    (joinParts B (child B).1 (child (A \ B)).1, A :: ((child B).2 ++ (child (A \ B)).2))
  else (joinParts B (child B).1 flat, A :: (child B).2)

def trial : (n : ℕ) → Finset V → (Fin n → Draw V b c) → (V → V) × List (Finset V)
  | 0,_,_ => (flat,[])
  | n+1,A,t =>
    if G.weight (last id ps) A = 0 then (flat,[])
    else
      let R := G.sample ps b c A (t 0)
      let B := G.trim ps b A R
      G.assemble (last id ps) A B (fun U => trial n U (Fin.tail t))

def passes (n : ℕ) (A : Finset V) (t : Fin n → Draw V b c) :=
  let result := G.trial ps b c n A t
  G.Cluster (last id ps) (conductance b) (gameRounds b c) n A result.1 result.2

variable {G P b c ps} {A : Finset V}

theorem Input.sample (g : G.Input b) (pos : 0 < G.weight (last id ps) A) (c : ℕ) :
    risk (fun t => G.CutMatchingAt (last id ps) A (G.sample ps b c A t) (conductance b)
      (gameRounds b c) 2) ≤ 1/2^c := by
  have game : G.Game (last id ps) A (conductance b) (gameRounds b c) :=
    ⟨pos,(parameters g.pos c).1,by exact_mod_cast gameRounds_ge g.pos c⟩
  have h : G.Strategy (last id ps) A (conductance b) (gameRounds b c) (G.policy ps b c A) := game.transition ps
  exact h.probability game g.unit g.size g.pos (g.volume (last id ps) A) rfl

theorem trial_cons {n : ℕ} (nz : G.weight (last id ps) A ≠ 0) (x : Draw V b c) (t : Fin n → Draw V b c) :
    G.trial ps b c (n+1) A (Fin.cons x t) =
      G.assemble (last id ps) A (G.trim ps b A (G.sample ps b c A x)) (fun U => G.trial ps b c n U t) := by
  rw [trial,ite_eq_right nz]
  simp

end GraphAlgorithms.Congestion.Network
