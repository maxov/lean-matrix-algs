import Algorithms.Graph.Congestion.Theory.Phase
import Algorithms.Graph.Congestion.Theory.Sparse

/-! Indexed matching extraction. The loop consumes the source list
and outgoing edge stacks. It emits one sparse entry per send, without
building a dense matching or traversing every edge of a path. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset Classical DynamicForest
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {G : Network V E} {f : E → ℝ} {F : Finset E} {s t : V} {D : V → V → Prop}
  {w : ℕ}

structure Transfers (V : Type) where
  entries : List (Shipment V)
  charge : ℕ
  splices : ℕ

def shipments (xs : List (Shipment V)) :=
  xs.foldr (fun (s,t,q) M => augment M s t q) 0

def Transfers.matrix (z : Transfers V) := shipments z.entries

def EngineStep.collect (z : EngineStep V E) (r : Transfers V) : Transfers V :=
  ⟨z.transfer.toList ++ r.entries,r.charge+1+z.cuts,z.splices+r.splices⟩

omit [Fintype V] [Fintype E] in
theorem EngineStep.matrix (z : EngineStep V E) (r : Transfers V) :
    (z.collect r).matrix = record z.transfer r.matrix := by
  unfold Transfers.matrix collect
  cases z.transfer with
  | none => rfl
  | some x => rfl

def drain (G : Network V E) (w n : ℕ) : ℕ → Engine V E → Transfers V
  | 0,_ => ⟨[],0,0⟩
  | k+1,a => match G.phase a w n with
    | none => ⟨[],0,0⟩
    | some z => z.collect (drain G w n k z.next)

theorem Running.drain {a : Engine V E} (ok : G.Running a f F D)
    (size : Fintype.card V < 2^w) (k : ℕ) (enough : fuel a f F ≤ k) :
    let z := G.drain w (Fintype.card V) k a
    G.Extraction a.supply a.sink f F z.matrix z.charge ∧ z.entries.length ≤ z.charge ∧
      z.entries.length ≤ pending a.supply a.sink f ∧
      z.splices ≤ G.debt f F D + z.charge*(4*(1+3*w)) := by
  induction k generalizing a f F D with
  | zero =>
    have z : (live a.supply).card = 0 := by unfold fuel credit pending at enough; omega
    exact ⟨.done (no_supply (card_eq_zero.mp z)),le_rfl,Nat.zero_le _,Nat.zero_le _⟩
  | succ k ih =>
    have step := ok.phase size
    rw [Network.drain]
    cases eq : G.phase a w (Fintype.card V) with
    | none =>
      rw [eq] at step
      exact ⟨.done step,le_rfl,Nat.zero_le _,Nat.zero_le _⟩
    | some x =>
      rw [eq] at step
      change G.Advances a f F D w x at step
      obtain ⟨j,T,L,next,drop,work,send,rest⟩ := step.step
      obtain ⟨run,count,num,cost⟩ := ih next (by omega)
      dsimp only
      rw [EngineStep.matrix]
      refine ⟨rest _ _ run,?_,?_,?_⟩
      · have le : x.transfer.toList.length ≤ 1 := by cases x.transfer <;> simp
        simp only [EngineStep.collect,List.length_append]
        omega
      · simp only [EngineStep.collect,List.length_append]
        omega
      · simp only [EngineStep.collect,Nat.add_mul] at work ⊢
        omega

theorem Running.drain_positive {a : Engine V E} (ok : G.Running a f F D)
    (size : Fintype.card V < 2^w) (k : ℕ) :
    ∀ z ∈ (G.drain w (Fintype.card V) k a).entries, 0 < z.2.2 := by
  induction k generalizing a f F D with
  | zero => simp [Network.drain]
  | succ k ih =>
    have step := ok.phase size
    rw [Network.drain]
    cases eq : G.phase a w (Fintype.card V) with
    | none => simp
    | some x =>
      rw [eq] at step
      change G.Advances a f F D w x at step
      obtain ⟨_,_,_,next,_⟩ := step.step
      intro z hz
      exact (List.mem_append.mp hz).elim (step.positive z) (ih next z)

def pathWidth (V : Type) [Fintype V] :=
  if Fintype.card V = 0 then 0 else Nat.log2 (Fintype.card V)+1

omit [DecidableEq V] [Fintype E] in
theorem pathWidth_size (V : Type) [Fintype V] : Fintype.card V < 2^pathWidth V :=
  by
    unfold pathWidth; split
    next z => simp [z]
    exact Nat.lt_log2_self

def fastExtract (G : Network V E) (b r : V → ℝ) (f : E → ℝ) : Transfers V :=
  G.drain (pathWidth V) (Fintype.card V) (credit b r f ∅) (G.startEngine b r f)

variable {b r : V → ℝ}

theorem fastExtract_spec (le : ∀ v, b v - r v ≤ G.net f v) (hb : ∀ u, 0 ≤ b u)
    (hr : ∀ v, 0 ≤ r v) :
    let z := G.fastExtract b r f
    G.Extraction b r f ∅ z.matrix z.charge ∧ z.charge ≤ credit b r f ∅ ∧
    z.entries.length ≤ z.charge ∧ z.splices ≤ z.charge*(4*(1+3*pathWidth V)) := by
  have proof := (startEngine_spec le hb hr).drain (pathWidth_size V) _ le_rfl
  have cost := proof.2.2.2
  have eq : G.debt f ∅ (fun _ _ => False) = 0 := by
    simp [debt,DynamicForest.potential,due,Heavy,successor]
  rw [eq,zero_add] at cost
  exact ⟨proof.1,proof.1.cost (G.empty_forest f),proof.2.1,cost⟩


theorem fast_positive (le : ∀ v, b v - r v ≤ G.net f v) (hb : ∀ u, 0 ≤ b u)
    (hr : ∀ v, 0 ≤ r v) :
    ∀ z ∈ (G.fastExtract b r f).entries, 0 < z.2.2 :=
  (startEngine_spec le hb hr).drain_positive (pathWidth_size V) _

theorem fast_entries (le : ∀ v, b v - r v ≤ G.net f v) (hb : ∀ u, 0 ≤ b u)
    (hr : ∀ v, 0 ≤ r v) :
    (G.fastExtract b r f).entries.length ≤ pending b r f :=
  ((startEngine_spec le hb hr).drain (pathWidth_size V) _ le_rfl).2.2.1

theorem fast_splices (size : Fintype.card V < 2^w) (le : ∀ v, b v-r v ≤ G.net f v)
    (hb : ∀ u, 0 ≤ b u) (hr : ∀ v, 0 ≤ r v) :
    let z := G.fastExtract b r f
    z.splices ≤ 4*z.charge*(1+3*w) := by
  have width : pathWidth V ≤ w := by
    unfold pathWidth
    split
    · exact Nat.zero_le _
    next ne => exact (Nat.log2_lt ne).mpr size
  intro z
  apply (fastExtract_spec le hb hr).2.2.2.trans
  rw [mul_comm 4 z.charge,mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

end GraphAlgorithms.Congestion.Network
