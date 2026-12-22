import Algorithms.Graph.Congestion.Shrink

/-! Use the measured parent weight to skip the game on a zero-weight
region. Otherwise produce a mask and the right child's weight, then
apply the shrink test. The weight pass can share data with the game. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [FairRoutine V E]
    {G : Network V E} {ps : List (V → V)} {b k n w F H endAt : ℕ} {s : D}
    {l : Layout n} {e : V ≃ Fin n} {x : Region V b k} {weigh game : Block}
    {extra : Finset V → D → Prop}

def Weighs (G : Network V E) (ps : List (V → V)) (l : Layout n) (e : V ≃ Fin n)
    (x : Region V b k) (w F endAt : ℕ) (s : D) (extra : Finset V → D → Prop) (weigh : Block) :=
  ∀ a xs ys u, Reached G ps x (a::xs) ys → 0 < a.remaining → a.remaining < 2^w →
    Active l e a xs ys u → u.regs 15 = .inl a.remaining → Preserved l endAt s u →
    ∃ v, ExecWithin w weigh u v (F*G.regionCharge b k a) ∧ Active l e a xs ys v ∧
      Weighed G ps a v ∧ extra a.vertices v ∧ Preserved l endAt s v

def Produces (G : Network V E) (ps : List (V → V)) (l : Layout n) (e : V ≃ Fin n)
    (x : Region V b k) (w H endAt : ℕ) (s : D) (extra : Finset V → D → Prop) (game : Block)
    (post : Finset V → Draw V b k → D → Prop) :=
  ∀ d A (tape : Fin (d+1) → Draw V b k) xs ys u,
    let a := Region.mk (d+1) A tape
    Reached G ps x (a::xs) ys → d+1 < 2^w → 0 < G.weight (last id ps) A →
    Active l e a xs ys u → Weighed G ps a u → extra A u → Preserved l endAt s u →
    ∃ v, ExecWithin w game u v (H*G.regionCharge b k a) ∧ Active l e a xs ys v ∧
      Weighed G ps a v ∧ post A (tape 0) v ∧ Preserved l endAt s v

abbrev Divides (G : Network V E) (ps : List (V → V)) (l : Layout n) (e : V ≃ Fin n)
    (x : Region V b k) (w H endAt : ℕ) (s : D) (extra : Finset V → D → Prop) (game : Block) :=
  Produces G ps l e x w H endAt s extra game (Divided G ps l e)

def decideRegion (weigh game : Block) : Block :=
  .seq weigh (.branch (.test .lt ![11,8]) (.seq game shrink) (.op (.copy 23 0)))

theorem decideRegion_spec (wt : Weighs G ps l e x w F endAt s extra weigh)
    (cut : Divides G ps l e x w H endAt s extra game) :
    Prepares G ps l e x w (F+H+8) endAt s (decideRegion weigh game) := by
  rintro ⟨_|d,A,tape⟩ xs ys u reach pos fit act dep before
  · contradiction
  let a := Region.mk (d+1) A tape
  obtain ⟨v,load,active,data,aux,safe⟩ := wt a xs ys u reach pos fit act dep before
  have test := lt_eval w data.zero data.parent
  change _ = some (decide (0 < G.weight (last id ps) A)) at test
  have unit : 1 ≤ G.regionCharge b k a := Nat.succ_pos _
  have le : F*G.regionCharge b k a + (H*G.regionCharge b k a+8) ≤
      (F+H+8)*G.regionCharge b k a := by rw [Nat.add_mul,Nat.add_mul]; omega
  by_cases positive : 0 < G.weight (last id ps) A
  · obtain ⟨z,run,h,measured,divided,ok⟩ :=
      cut d A tape xs ys v reach fit positive active data aux safe
    obtain ⟨t,last,out,ans,mem⟩ := decide_split h fit positive.ne' measured divided
    obtain ⟨cost,bound,exec⟩ := run.seq last
    change cost ≤ H*G.regionCharge b k a+7 at bound
    refine ⟨t,?_,out,ans,fun j hj => (congrFun mem j).trans (ok j hj)⟩
    apply Cslib.Program.ExecWithin.mono _ le
    exact load.seq ⟨cost+1,by omega,.branch_pos (test.trans (congrArg some (decide_eq_true positive))) exec⟩
  have z := le_antisymm (not_lt.mp positive) (G.weight_nonneg (last id ps) A)
  have flag := exec_copy (dst := 23) active.data.zero (Nat.two_pow_pos w)
  have fr : Frame (M := real) ({10,15,20,23} : Set Reg) ∅ v (v.set 23 (.inl 0)) :=
    (Frame.set ..).mono (by simp) (by rfl)
  refine ⟨_,?_,active.keep fr,?_,safe⟩
  · apply Cslib.Program.ExecWithin.mono _ le
    exact load.seq ⟨3,by omega,.branch_neg (test.trans (congrArg some (decide_eq_false positive))) flag⟩
  simp only [Answer,expandRegion,ite_eq_left z]
  exact Decision.leaf rfl

end GraphAlgorithms.Congestion.Network.Traversal
