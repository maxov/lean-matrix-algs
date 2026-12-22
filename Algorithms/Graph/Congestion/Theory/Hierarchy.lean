import Algorithms.Graph.Congestion.Theory.Transfer

/-! The bottom-up congestion-approximator of Li, Rao and Wang
(https://arxiv.org/abs/2407.04976), Theorem 4.1, Lemma 4.2 and Claim 5.2. -/
noncomputable section
namespace GraphAlgorithms.Congestion
open Finset

variable {V E : Type}

/-- One partition for each nonempty suffix, ordered finest first. -/
def levels (P : V → V) : List (V → V) → List (V → V)
  | [] => [P]
  | Q :: qs => common P (Q :: qs) :: levels Q qs

@[simp] theorem levels_length (P : V → V) (ps : List (V → V)) :
    (levels P ps).length = ps.length + 1 := by
  induction ps generalizing P <;> simp [levels, *]

theorem common_mem (P : V → V) (ps : List (V → V)) : common P ps ∈ levels P ps := by
  cases ps <;> simp [levels,common]

def last (P : V → V) (ps : List (V → V)) := (P :: ps).getLast (by simp)

def quality (L : ℕ) (α β : ℝ) := 16 * (L : ℝ)^2 * α * β

namespace Network
variable [DecidableEq V] [Fintype V] [Fintype E] {G : Network V E}
  {α β : ℝ} {P : V → V} {ps : List (V → V)} {d : V → ℝ}

/-- Successive spreads of the *original* demand have equal mass on each
coarser block. Composing their flows telescopes without changing later tests. -/
theorem telescope (ha : 1 ≤ α) (hb : 1 ≤ β)
    (chain : (P :: ps).IsChain (G.Step α β))
    (tests : ∀ R ∈ levels P ps, G.Tests R d)
    (L : ℝ) (len : (ps.length : ℝ) ≤ L) :
    G.Routes (G.spread (common P ps) d - G.spread (last P ps) d)
      (ps.length * (16 * L * α * β)) := by
  induction ps generalizing P with
  | nil =>
    refine ⟨0, ?_, ?_⟩
    · ext
      simp [net,common,last]
    · intro e
      simp
  | cons Q qs ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one] at len
    have t := G.spread_spec (tests _ (common_mem P (Q :: qs)))
    rw [levels] at tests
    have tail := fun R hr => tests R (List.mem_cons_of_mem _ hr)
    have u := G.spread_spec (tail _ (common_mem Q qs))
    let R := common Q qs
    let T := common P (Q :: qs)
    have ref : Finer T R := fun x y h => ((refine_eq _ _ x y).mp h).2
    have a := (t.1.coarsen ref).coarsen (common_finer Q qs)
    have b := u.1.coarsen (common_finer Q qs)
    have bal : Agrees Q (G.spread T d - G.spread R d) 0 := by
      intro x
      simp only [Pi.sub_apply, sum_sub_distrib, T, R, a x, b x, sub_self, Pi.zero_apply,
        sum_const_zero]
    have small (v : V) : |(G.spread T d - G.spread R d) v| ≤ 2 * G.degree T v := by
      rw [Pi.sub_apply, two_mul]
      exact (abs_sub _ _).trans (add_le_add (t.2 v) ((u.2 v).trans (G.degree_mono ref v)))
    obtain ⟨f,hf,cf⟩ := route_level ha hb chain len bal small
    obtain ⟨g,hg,cg⟩ := ih (List.isChain_cons_cons.mp chain).2 tail (by linarith)
    refine ⟨f+g, ?_, ?_⟩
    · rw [net_add, hf, hg]
      change _ + (G.spread R d - G.spread (last Q qs) d) = G.spread T d - G.spread (last Q qs) d
      exact sub_add_sub_cancel _ _ _
    apply (cf.add cg).mono
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by ring)

theorem discrete_spread (G : Network V E) (ps : List (V → V)) (d : V → ℝ)
    (tests : ∀ R ∈ levels id ps, G.Tests R d) : G.spread (common id ps) d = d := by
  have a := (G.spread_spec (tests _ (common_mem id ps))).1.coarsen (common_finer id ps)
  ext v
  have eq : block id v = {v} := by ext; simp
  simpa [eq] using a v

/-- Lemma 4.2. Works even before the last partition has coalesced. -/
theorem pseudo (ha : 1 ≤ α) (hb : 1 ≤ β)
    (chain : (id :: ps).IsChain (G.Step α β))
    (tests : ∀ R ∈ levels id ps, G.Tests R d) :
    ∃ r, (∀ v, |r v| ≤ G.degree (last id ps) v) ∧
      G.Routes (d - r) (quality (ps.length+1) α β) := by
  have t := telescope ha hb chain tests (ps.length+1) (by linarith)
  rw [discrete_spread G ps d tests] at t
  have endMem (P : V → V) (qs : List (V → V)) : last P qs ∈ levels P qs := by
    induction qs generalizing P with
    | nil => simp [last,levels]
    | cons Q qs ih => exact List.mem_cons_of_mem _ (ih Q)
  obtain ⟨f,eq,hf⟩ := t
  refine ⟨_, (G.spread_spec (tests _ (endMem id ps))).2, f, eq, hf.mono ?_⟩
  unfold quality
  rw [Nat.cast_add, Nat.cast_one]
  have pos : 0 ≤ 16 * ((ps.length:ℝ)+1) * α * β := by
    have : 0 ≤ α := by linarith
    have : 0 ≤ β := by linarith
    positivity
  linarith

/-- Theorem 4.1. A zero final boundary suffices, including on disconnected
inputs where there may be several closed components. -/
theorem approximator (ha : 1 ≤ α) (hb : 1 ≤ β)
    (chain : (id :: ps).IsChain (G.Step α β))
    (closed : ∀ v, G.degree (last id ps) v = 0)
    (tests : ∀ R ∈ levels id ps, G.Tests R d) :
    G.Routes d (quality (ps.length+1) α β) := by
  obtain ⟨r,b,route⟩ := pseudo ha hb chain tests
  have z : r = 0 := funext fun v => abs_nonpos_iff.mp ((b v).trans (closed v).le)
  simpa [z] using route

theorem decay (chain : (P :: ps).IsChain (G.Step α β)) :
    2 ^ ps.length * (∑ v, G.degree (last P ps) v) ≤ ∑ v, G.degree P v := by
  induction ps generalizing P with
  | nil => simp [last]
  | cons Q qs ih =>
    obtain ⟨step,tail⟩ := List.isChain_cons_cons.mp chain
    have h := step.move.bound univ
    rw [cut_univ,mul_zero,add_zero] at h
    change 2 ^ (qs.length+1) * (∑ v, G.degree (last Q qs) v) ≤ _
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih tail) (by norm_num : (0:ℝ) ≤ 2)).trans h

/-- Claim 5.2 with a concrete stopping rule. -/
theorem closed_of_length (chain : (P :: ps).IsChain (G.Step α β))
    (unit : ∀ e, 1 ≤ G.cap e) (len : ∑ v, G.degree P v < 2 ^ ps.length) :
    ∀ v, G.degree (last P ps) v = 0 := by
  have b := (decay chain).trans_lt len
  have small : (∑ v, G.degree (last P ps) v) < 1 := by
    by_contra! h
    exact b.not_ge (le_mul_of_one_le_right (by positivity) h)
  rw [degree_sum] at small
  simp only [mem_univ, ite_true] at small
  have same (e : E) : last P ps (G.src e) = last P ps (G.dst e) := by
    by_contra h
    have ub := (single_le_sum (f := fun i =>
      if last P ps (G.src i) = last P ps (G.dst i) then 0 else G.cap i + G.cap i)
      (fun i _ => by split <;> linarith [unit i]) (mem_univ e)).trans_lt small
    rw [ite_eq_right h] at ub
    linarith [unit e]
  intro v
  simp [degree,same]

end Network
end GraphAlgorithms.Congestion
