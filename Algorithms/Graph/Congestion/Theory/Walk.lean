import Algorithms.Foundations.Recursion.Pending
import Algorithms.Graph.Congestion.Theory.Schedule

/-! Traverse a level using a stack of regions. Each child receives the
tail of its parent's draw sequence. The credit includes empty children
and the final right branch, even when it requires no further games. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open RAMLib RAMLib.Sequence Finset Classical
variable {V E : Type}

structure Region (V : Type) (b k : ℕ) where
  remaining : ℕ
  vertices : Finset V
  draws : Fin remaining → Draw V b k

variable [DecidableEq V] [Fintype V] [Fintype E] [FairRoutine V E] (G : Network V E)
    (ps : List (V → V)) (b k : ℕ)

def terminal (A : Finset V) : Region V b k := ⟨0,A,Fin.elim0⟩

def expandRegion : Region V b k → List (Region V b k) × List (V × List V)
  | ⟨0,A,_⟩ => ([],(BlockLabels.leaf (vertexOrder A)).groups)
  | ⟨n+1,A,t⟩ =>
    if G.weight (last id ps) A = 0 then ([],(BlockLabels.leaf (vertexOrder A)).groups)
    else
      let B := G.trim ps b A (G.sample ps b k A (t 0))
      let l : Region V b k := ⟨n,B,Fin.tail t⟩
      let r := if G.reduced (last id ps) A (A \ B) 2 then
        (⟨n,A \ B,Fin.tail t⟩ : Region V b k) else terminal b k (A \ B)
      ([l,r],[])

def regionCharge (x : Region V b k) := G.regionSize x.vertices+1

def regionCredit (x : Region V b k) := (3*x.remaining+1)*G.regionSize x.vertices+1

theorem region_pay (x : Region V b k) :
    G.regionCharge b k x +
      ((G.expandRegion ps b k x).1.map (G.regionCredit b k)).sum ≤ G.regionCredit b k x := by
  rcases x with ⟨_|n,A,t⟩
  · simp [expandRegion,regionCharge,regionCredit]
  rw [expandRegion]
  split
  · simp only [List.map_nil,List.sum_nil,regionCharge,regionCredit,Nat.add_mul,Nat.one_mul]
    omega
  next nz =>
    let B := G.trim ps b A (G.sample ps b k A (t 0))
    have sub : B ⊆ A := G.trim_subset ps b sdiff_subset
    have size : G.regionSize (A \ B) + G.regionSize B = G.regionSize A :=
      sum_sdiff (f := G.records) sub
    have pos : 1 ≤ G.regionSize A := by
      have ne : A ≠ ∅ := fun e => by simp [weight,e] at nz
      exact (card_pos.mpr (ne_empty_iff_nonempty.mp ne)).trans_le
        ((Nat.le_add_right _ _).trans (G.induced_size A))
    have cost := congrArg ((3*n+1)*·) size
    rw [Nat.mul_add] at cost
    have eq : 3*(n+1)+1 = (3*n+1)+3 := by omega
    have low : G.regionSize (A \ B) ≤ (3*n+1)*G.regionSize (A \ B) :=
      Nat.le_mul_of_pos_left _ (by omega)
    unfold B at size cost low
    dsimp only
    split <;> simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,regionCredit,
      regionCharge,terminal,Nat.mul_zero,Nat.zero_add,Nat.one_mul,eq,Nat.add_mul (3*n+1) 3] <;> omega

def walk : Worklist (Region V b k) (V × List V) where
  expand := G.expandRegion ps b k
  credit := G.regionCredit b k
  decreases x := by
    have h := G.region_pay ps b k x
    unfold regionCharge at h
    omega

def regionResult (x : Region V b k) :=
  (G.leafLabels ps b k vertexOrder x.remaining x.vertices x.draws).groups

theorem walk_result (x : Region V b k) :
    (G.walk ps b k).loop.finish (Worklist.start x) = ([],G.regionResult ps b k x) := by
  apply Worklist.finish
  rintro ⟨_|n,A,t⟩
  · simp [regionResult,leafLabels,walk,expandRegion]
  simp only [regionResult,leafLabels,walk,expandRegion]
  split
  · simp
  dsimp only
  split <;> simp [BlockLabels.join,regionResult,terminal,leafLabels]

theorem walk_work (x : Region V b k) :
    (G.walk ps b k).loop.total (Worklist.charge (G.regionCharge b k)) (Worklist.start x) ≤
      (3*x.remaining+1)*G.regionSize x.vertices+1 :=
  (G.walk ps b k).total _ (G.region_pay ps b k) x

theorem walk_step {D : ℕ} {s : Worklist.State (Region V b k) (V × List V)}
    (ok : Worklist.Fits Region.remaining D s.1) :
    Worklist.Fits Region.remaining D ((G.walk ps b k).loop.next s).1 := by
  refine (G.walk ps b k).bounded_step ?_ ok
  rintro ⟨_|n,A,t⟩ xs h
  · exact h.2
  simp only [walk,expandRegion]
  split
  · exact h.2
  dsimp only
  split <;> exact h.pair (Nat.lt_succ_self _) (by simp [terminal])

theorem walk_fits {D : ℕ} (x : Region V b k) (le : x.remaining ≤ D) (i : ℕ) :
    Worklist.Fits Region.remaining D ((G.walk ps b k).loop.next^[i] (Worklist.start x)).1 :=
  (G.walk ps b k).stackInvariant (Worklist.Fits Region.remaining D)
    ⟨le,trivial⟩ (fun _ => G.walk_step ps b k) i

theorem walk_stack (x : Region V b k) (i : ℕ) :
    (((G.walk ps b k).loop.next^[i] (Worklist.start x)).1.length ≤ x.remaining+1) :=
  (G.walk_fits ps b k x le_rfl i).length

end GraphAlgorithms.Congestion.Network
