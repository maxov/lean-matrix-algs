import Algorithms.Graph.Congestion.Theory.Relabel
import Algorithms.Graph.Congestion.Theory.Success
import Algorithms.Graph.Congestion.Theory.Depth

/-! Bottom-up construction. A constant balance threshold allows
logarithmic depth even though each game takes quadratically many rounds
in the bit length. We charge overlapping parent flows at every depth. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {G : Network V E} {b c : ℕ} {ps : List (V → V)} {xs : List (Finset V)}

def depth (b : ℕ) := 72*b
def conductance (b : ℕ) := 1 / (192*(depth b : ℝ))
def alpha (b c : ℕ) := depth b * mixPrice (conductance b) (gameRounds b c)
def beta (b : ℕ) : ℝ := 6 * (depth b : ℝ)
def qualityBound (b c : ℕ) := quality (b+1) (alpha b c) (beta b)

theorem parameters (hb : 0 < b) (c : ℕ) :
    0 < conductance b ∧ conductance b ≤ 1/24 ∧ 192*conductance b*depth b ≤ 1 ∧
      1 ≤ alpha b c ∧ 1 ≤ beta b := by
  have dp : 1 ≤ (depth b : ℝ) := by exact_mod_cast (by unfold depth; omega : 1 ≤ depth b)
  have hp : 0 < conductance b := by unfold conductance; positivity
  refine ⟨hp,one_div_le_one_div_of_le (by norm_num) (by linarith),?_,?_,?_⟩
  · unfold conductance
    field_simp
    exact le_rfl
  · have nn : 0 ≤ (1+24*conductance b)*(5*gameRounds b c/conductance b) := by positivity
    exact one_le_mul_of_one_le_of_one_le dp (by unfold mixPrice; linarith)
  unfold beta
  linarith

structure Input (G : Network V E) (b : ℕ) : Prop where
  pos : 0 < b
  unit : ∀ e, 1 ≤ G.cap e
  size : 4*(Fintype.card V : ℝ)^3 ≤ 2^b
  vol : 2 * ∑ e, G.cap e < 2^b

theorem Input.volume (g : G.Input b) (P : V → V) (A : Finset V) : G.weight P A < 2^b :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun v _ _ => G.degree_nonneg _ v)).trans_lt
    ((G.degree_total_le _).trans_lt g.vol)

theorem Input.round (g : G.Input b) (hc : 0 < c) (ps : List (V → V)) :
    G.Round (last id ps) (depth b) (conductance b) (gameRounds b c) := by
  have hp := (parameters g.pos c).1
  apply round_of_cut_matching hp
  intro A _ pos
  have t : (2:ℝ) ≤ gameRounds b c := by exact_mod_cast gameRounds_ge g.pos c
  exact Game.exists_cut hc ⟨pos,hp,t⟩ g.unit g.size g.pos (g.volume _ _) rfl

/-- Chronological trace. Each new partition uses the last partition
of the prefix, and all submitted regions are retained in the log. -/
inductive Build (G : Network V E) (b c : ℕ) :
    List (V → V) → List (Finset V) → Prop
  | start : Build G b c [] []
  | extendNamed {ps xs Q ys R} (prev : Build G b c ps xs)
      (calls : G.Cluster (last id ps) (conductance b) (gameRounds b c) (depth b) univ Q ys)
      (same : SamePartition Q R) :
      Build G b c (ps ++ [R]) (xs ++ ys)

theorem Build.extend {Q : V → V} {ys : List (Finset V)} (prev : G.Build b c ps xs)
    (calls : G.Cluster (last id ps) (conductance b) (gameRounds b c) (depth b) univ Q ys) :
    G.Build b c (ps ++ [Q]) (xs ++ ys) :=
  prev.extendNamed calls (fun _ _ => Iff.rfl)

theorem Build.work (h : G.Build b c ps xs) (w : V → ℕ) :
    (xs.map (fun C => ∑ v ∈ C, w v)).sum ≤ ps.length * depth b * ∑ v, w v := by
  induction h with
  | start => simp
  | extendNamed prev calls _ ih =>
    rw [List.map_append,List.sum_append,List.length_append,List.length_singleton,Nat.succ_mul,add_mul]
    exact Nat.add_le_add ih (calls.work w)

theorem Build.chain (h : G.Build b c ps xs) (hb : 0 < b) :
    (id :: ps).IsChain (G.Step (alpha b c) (beta b)) := by
  obtain ⟨hp,_,room,_⟩ := parameters hb c
  have t : (2:ℝ) ≤ gameRounds b c := by exact_mod_cast gameRounds_ge hb c
  induction h with
  | start => simp
  | @extendNamed ps xs Q ys R prev calls same ih =>
    rw [← List.cons_append]
    apply ih.append (by simp)
    intro x hx y hy
    have e : (id :: ps).getLast? = some (last id ps) := List.getLast?_eq_some_getLast (by simp)
    rw [e] at hx
    simp at hx hy
    subst x y
    apply Network.Step.relabel _ same
    exact ⟨calls.mixes hp (by linarith),(calls.output hp.le).transfer hp.le room⟩

theorem Input.build (g : G.Input b) (hc : 0 < c) (i : ℕ) :
    ∃ ps xs, List.length ps = i ∧ G.Build b c ps xs := by
  induction i with
  | zero => exact ⟨[],[],rfl,.start⟩
  | succ i ih =>
    obtain ⟨ps,xs,len,h⟩ := ih
    obtain ⟨hp,sm,room,_⟩ := parameters g.pos c
    obtain ⟨Q,ys,calls,_⟩ := recursive_step (gameRounds_ge g.pos c) g.unit g.vol hp sm
      (depth b) rfl room (g.round hc ps)
    exact ⟨_,_,by simp [len],h.extend calls⟩

theorem Build.routes (h : G.Build b c ps xs) (g : G.Input b) (len : ps.length = b)
    {d : V → ℝ} (tests : ∀ R ∈ levels id ps, G.Tests R d) :
    G.Routes d (qualityBound b c) := by
  have chain := h.chain g.pos
  have closed := closed_of_length chain g.unit (by rw [len]; exact (G.degree_total_le _).trans_lt g.vol)
  obtain ⟨_,_,_,ha,hb⟩ := parameters g.pos c
  simpa only [len,qualityBound] using approximator ha hb chain closed tests

/-- Theorem 5.1 with an explicit trace and a bound on the total
weighted number of visits. -/
theorem bottom_up (g : G.Input b) (hc : 0 < c) :
    ∃ ps xs, List.length ps = b ∧ G.Build b c ps xs ∧
      (∀ w : V → ℕ, (xs.map (fun C => ∑ v ∈ C, w v)).sum ≤ b * depth b * ∑ v, w v) ∧
      (∀ d, (∀ R ∈ levels id ps, G.Tests R d) → G.Routes d (qualityBound b c)) := by
  obtain ⟨ps,xs,len,h⟩ := g.build hc b
  exact ⟨ps,xs,len,h,fun w => by simpa [len] using h.work w,fun _ => h.routes g len⟩

end GraphAlgorithms.Congestion.Network
