import Algorithms.Graph.Congestion.Theory.PathCosts
import Algorithms.Graph.Congestion.Theory.Pricing
import Algorithms.Graph.Congestion.Game

/-! Charge the fair calls on the observed inputs. Match each COO and
scatter execution to the actual region, prefix and draw. Siblings
consume the same remaining tape but incur separate charges. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms Classical
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [FairRoutine V E]
  (G : Network V E) (ps : List (V → V)) (b k w : ℕ) (fee : FairFee V) (H : ℕ)

def VisitRun (A : Finset V) (t : Draw V b k) (cost : ℕ) :=
  let T := gameRounds b k
  let R := G.sample ps b k A t
  G.treeEdits A ps b k t ≤ editRate b * G.treeCost ps b k A t ∧
  (∀ Q ∈ levels id ps, Indexed.CompactRun A Q (G.trimSupply A R) w) ∧
  ∃ a d c, G.Projections A w (G.policy ps b k A) T (.start A) t a ∧
    G.ExtractRuns A b k ps t d ∧ G.ScanRun ps A w b k t c ∧
    cost = G.oracleCost ps b k A fee t + (T+1)*(H*G.regionSize A) +
      d + c + a

def TrialRun : (n : ℕ) → Finset V → (Fin n → Draw V b k) → ℕ → Prop
  | 0,_,_,a => a = 0
  | n+1,A,t,a =>
    if G.weight (last id ps) A = 0 then a = 0 else
      let B := G.trim ps b A (G.sample ps b k A (t 0))
      ∃ x y z, G.VisitRun ps b k w fee H A (t 0) x ∧
        TrialRun n B (Fin.tail t) y ∧
        (if G.reduced (last id ps) A (A \ B) 2 then
          TrialRun n (A \ B) (Fin.tail t) z else z = 0) ∧ a = x+(y+z)

variable {G ps b k w fee} {A : Finset V} {F : ℕ}

theorem Equipped.visit_run (h : G.Equipped b k ps A) (g : G.Input b)
    (len : ps.length ≤ b) (price : G.Priced b k fee F)
    (wide : projectionWidth (Fintype.card V) (Fintype.card E) ≤ w) (t : Draw V b k) :
    ∃ a, G.VisitRun ps b k w fee H A t a ∧ a ≤ G.visitBudget b k F H A := by
  obtain ⟨scatter,a,d,c,run,ex,splits,bound⟩ := g.projection_run len h.1 wide t F H
  refine ⟨_,⟨g.treeEdits A ps k t,scatter,a,d,c,run,ex,splits,rfl⟩,?_⟩
  rw [mul_add (gameRounds b k+1)] at bound
  apply le_trans _ bound
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (h.oracleCost_le g len price t) _) _) _) _

theorem Input.trial_run (g : G.Input b) (len : ps.length ≤ b)
    (price : G.Priced b k fee F)
    (wide : projectionWidth (Fintype.card V) (Fintype.card E) ≤ w)
    (n : ℕ) (A : Finset V) (t : Fin n → Draw V b k)
    (ok : ∀ C ∈ (G.trial ps b k n A t).2, G.Equipped b k ps C) :
    ∃ a, G.TrialRun ps b k w fee H n A t a ∧
      a ≤ ((G.trial ps b k n A t).2.map (G.visitBudget b k F H)).sum := by
  induction n generalizing A with
  | zero => exact ⟨0,rfl,Nat.zero_le _⟩
  | succ n ih =>
    rw [Network.trial] at ok ⊢
    by_cases zero : G.weight (last id ps) A = 0
    · exact ⟨0,by simp [TrialRun,zero],Nat.zero_le _⟩
    simp only [ite_eq_right zero,assemble] at ok ⊢
    let B := G.trim ps b A (G.sample ps b k A (t 0))
    have good : G.Equipped b k ps A := ok A (by split <;> simp)
    obtain ⟨x,v,hx⟩ := good.visit_run H g len price wide (t 0)
    obtain ⟨y,l,hy⟩ := ih B (Fin.tail t) (fun C m => ok C (by split <;> simp [B] at m ⊢ <;> tauto))
    by_cases right : G.reduced (last id ps) A (A \ B) 2
    · obtain ⟨z,r,hz⟩ := ih (A \ B) (Fin.tail t) (fun C m => ok C (by
        unfold B at right
        simp only [ite_eq_left right,List.mem_cons,List.mem_append]
        exact .inr (.inr m)))
      refine ⟨x+(y+z),?_,?_⟩
      · rw [TrialRun,ite_eq_right zero]
        exact ⟨x,y,z,v,l,by rw [ite_eq_left right]; exact r,rfl⟩
      unfold B at right
      simp only [ite_eq_left right,List.map_cons,List.sum_cons,List.map_append,List.sum_append]
      exact Nat.add_le_add hx (Nat.add_le_add hy hz)
    refine ⟨x+(y+0),?_,?_⟩
    · rw [TrialRun,ite_eq_right zero]
      exact ⟨x,y,0,v,l,by rw [ite_eq_right right],rfl⟩
    unfold B at right
    simp only [ite_eq_right right,List.map_cons,List.sum_cons,add_zero]
    exact Nat.add_le_add hx hy

end GraphAlgorithms.Congestion.Network
