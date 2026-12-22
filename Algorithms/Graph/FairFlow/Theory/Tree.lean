import Algorithms.Graph.FairFlow.Theory.Explore

/-! An exact low-accuracy routing algorithm on an arbitrary undirected
network. Process discovery edges backwards, eliminating the balance
at each child with a single edge write. Disconnected graphs need no
special treatment provided the demand is routable. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  (G : Network V E)

omit [Fintype V] in
theorem Closed.zero {G : Network V E} {A : Finset V} (h : G.Closed A) (f : E → ℝ) :
    ∑ v ∈ A, G.net f v = 0 := by
  rw [net_sum]
  apply sum_eq_zero
  intro i _
  have eq : G.src i ∈ A ↔ G.dst i ∈ A := ⟨h (i,true),h (i,false)⟩
  simp [cross,eq]

variable [DecidableEq E]

def pushEdge (a : E × Bool) (q : ℝ) (i : E) : ℝ :=
  if i = a.1 then (if a.2 then -q else q) else 0

/-- Pair the flow table with the unsettled balances. -/
def gather (d : V → ℝ) : List (E × Bool) → (E → ℝ) × (V → ℝ)
  | [] => (0,d)
  | a::as =>
    let (f,u) := gather d as
    let q := u (G.child a)
    (f + pushEdge a q,u - pair (G.child a) (G.parent a) q)

omit [Fintype V] in
theorem net_push (a : E × Bool) (q : ℝ) :
    G.net (pushEdge a q) = pair (G.child a) (G.parent a) q := by
  ext v
  rcases a with ⟨i,_|_⟩ <;>
    simp [pushEdge,net,column,pair,mul_ite,child,parent,sub_mul,ite_mul]

omit [Fintype E] [DecidableEq E] in
theorem merge_abs (d : V → ℝ) {x y : V} (ne : x ≠ y) :
    ∑ v, |(d - pair x y (d x)) v| ≤ ∑ v, |d v| := by
  have h (v : V) : |(d - pair x y (d x)) v| ≤
      |d v| - (if x = v then |d x| else 0) + (if y = v then |d x| else 0) := by
    by_cases hx : x = v
    · subst v
      simp [pair,ne.symm]
    by_cases hy : y = v
    · subst v
      simpa [pair,hx] using abs_add_le (d y) (d x)
    simp [pair,hx,hy]
  simpa [sum_add_distrib,sum_sub_distrib] using sum_le_sum (s := univ) fun v _ => h v

variable {G} {A : Finset V} {L : List (E × Bool)} {d : V → ℝ}

omit [Fintype E] [DecidableEq E] in
theorem Growth.length (h : G.Growth A L) : L.length + A.card ≤ Fintype.card V := by
  induction h with
  | done => simp
  | restart v fresh _ _ ih => rw [card_insert_of_notMem fresh] at ih; omega
  | link a _ fresh _ ih =>
    rw [card_insert_of_notMem fresh] at ih
    rw [List.length_cons]
    omega

structure Gathered (G : Network V E) (A : Finset V) (d : V → ℝ)
    (f : E → ℝ) (u : V → ℝ) : Prop where
  law : G.net f = d-u
  settled : ∀ v ∉ A, u v = 0
  amount : ∑ v, |u v| ≤ ∑ v, |d v|
  free : ∀ i, G.src i ∈ A → G.dst i ∈ A → f i = 0
  cap : ∀ i, |f i| ≤ ∑ v, |d v|

theorem Growth.gathered (h : G.Growth A L) (sol : ∃ f, G.net f = d) :
    let (f,u) := G.gather d L
    G.Gathered A d f u := by
  induction h with
  | done =>
    refine ⟨?_,by simp,le_rfl,by simp,fun _ => ?_⟩
    · ext; simp [net]
    simpa using sum_nonneg (s := univ) (fun v _ => abs_nonneg (d v))
  | @restart A L v fresh closed rest ih =>
    let u := (G.gather d L).2
    have lone (x) (hx : x ∈ Aᶜ) (ne : x ≠ v) : u x = 0 :=
      ih.settled x (by simpa [ne] using mem_compl.mp hx)
    obtain ⟨g,eq⟩ := sol
    have cc : G.Closed Aᶜ := by
      rintro ⟨i,_|_⟩ hin
      · exact mem_compl.mpr fun bad => mem_compl.mp hin (closed (i,true) bad)
      exact mem_compl.mpr fun bad => mem_compl.mp hin (closed (i,false) bad)
    have zero := cc.zero (G.gather d L).1
    rw [ih.law] at zero
    have bal := cc.zero g
    rw [eq] at bal
    simp only [Pi.sub_apply,sum_sub_distrib,bal,zero_sub,neg_eq_zero] at zero
    have z : ∑ x ∈ Aᶜ, u x = 0 := zero
    rw [sum_eq_single v lone (fun bad => (bad (mem_compl.mpr fresh)).elim)] at z
    refine ⟨ih.law,fun x no => ?_,ih.amount,fun i a b =>
      ih.free i (mem_insert_of_mem a) (mem_insert_of_mem b),ih.cap⟩
    by_cases e : x = v
    · subst x; exact z
    exact lone x (mem_compl.mpr no) e
  | @link A L a old fresh rest ih =>
    let f := (G.gather d L).1
    let u := (G.gather d L).2
    let x := G.child a
    let y := G.parent a
    have ne : x ≠ y := fun eq => fresh (show x ∈ A from eq.symm ▸ (show y ∈ A from old))
    have clear : f a.1 = 0 := by
      have first : x ∈ insert x A := mem_insert_self _ _
      have second : y ∈ insert x A := mem_insert_of_mem old
      apply ih.free
      all_goals unfold x y child parent at *; split_ifs at * <;> assumption
    rw [gather]
    dsimp only
    refine ⟨?_,?_,(merge_abs u ne).trans ih.amount,?_,?_⟩
    · rw [net_add,ih.law,net_push]
      abel
    · intro v hv
      by_cases eq : x = v
      · subst v
        simp [pair,show G.child a = x from rfl,show G.parent a ≠ x from ne.symm]
      have no : y ≠ v := by rintro rfl; exact hv old
      have done : u v = 0 := ih.settled v (by simp [← show x = G.child a from rfl,Ne.symm eq,hv])
      change (u-pair x y (u x)) v = 0
      simp [pair,done,no,eq]
    · intro i a1 a2
      have diff : i ≠ a.1 := by
        rintro rfl
        exact fresh (by unfold child; split <;> assumption)
      simp [pushEdge,diff,ih.free i (mem_insert_of_mem a1) (mem_insert_of_mem a2)]
    intro i
    by_cases e : i = a.1
    · subst i
      have b := (single_le_sum (fun v _ => abs_nonneg (u v)) (mem_univ x)).trans ih.amount
      change |f a.1 + pushEdge a (u x) a.1| ≤ _
      unfold pushEdge
      rw [ite_eq_left (rfl : a.1 = a.1)]; split <;> simpa [clear] using b
    simpa [pushEdge,e] using ih.cap i

def treeRoute (G : Network V E) (d : V → ℝ) := (G.gather d G.spanning).1

theorem treeRoute_spec (G : Network V E) (sol : ∃ f, G.net f = d) :
    G.net (G.treeRoute d) = d ∧ ∀ i, |G.treeRoute d i| ≤ ∑ v, |d v| := by
  have g := G.spanning_spec.gathered sol
  have z : (G.gather d G.spanning).2 = 0 := funext fun v => g.settled v (notMem_empty _)
  exact ⟨g.law.trans (by rw [z,sub_zero]),g.cap⟩

end GraphAlgorithms.Congestion.Network
