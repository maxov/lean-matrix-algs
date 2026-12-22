import Algorithms.Graph.Congestion.Theory.Partition

/-! Inter-level transfer and simultaneous mixing. A slack flow routes
most of the demand. Restriction to internal edges makes the residual
balanced on the new parts, where the mixing bound applies. -/
noncomputable section
namespace GraphAlgorithms.Congestion
open Finset
variable {V E : Type}

/-- Common refinement of a nonempty suffix. -/
def common (P : V → V) : List (V → V) → V → V
  | [] => P
  | Q :: qs => refineBy P (common Q qs)

theorem common_finer (P : V → V) (ps : List (V → V)) : Finer (common P ps) P := by
  cases ps with
  | nil => exact fun _ _ h => h
  | cons Q qs => exact fun x y h => ((refine_eq _ _ x y).mp h).1

namespace Network
variable [DecidableEq V] [Fintype V] [Fintype E] (G : Network V E)

/-- Simultaneous mixing of the boundary degrees within each new part. -/
def Mixes (P Q : V → V) (α : ℝ) : Prop :=
  ∀ d : V → ℝ, Agrees Q d 0 → (∀ v, |d v| ≤ G.degree (refineBy P Q) v) →
    G.Routes d α

/-- Move the new boundary supply to at most half the old degree. -/
def Transfer (P Q : V → V) (β : ℝ) : Prop :=
  ∃ r : V → ℝ, (∀ v, 0 ≤ r v ∧ 2 * r v ≤ G.degree P v) ∧
    G.Routes (G.degree Q - r) β

structure Step (α β : ℝ) (P Q : V → V) : Prop where
  mix : G.Mixes P Q α
  move : G.Transfer P Q β

variable {G} {P Q : V → V} {ps : List (V → V)} {α β : ℝ}

omit [Fintype V] in
theorem Transfer.bound (h : G.Transfer P Q β) (S : Finset V) :
    2 * ∑ v ∈ S, G.degree Q v ≤ ∑ v ∈ S, G.degree P v + 2 * β * G.cut S := by
  obtain ⟨r,hr,f,eq,hf⟩ := h
  have ub := (le_abs_self _).trans (hf.cut_le S)
  rw [eq] at ub
  simp only [Pi.sub_apply,sum_sub_distrib] at ub
  have low := sum_le_sum (s := S) fun v _ => (hr v).2
  rw [← mul_sum] at low
  linarith

/-- The factor two on the new degree prevents a geometric loss over
the hierarchy. -/
theorem suffix_bound (h : (P :: ps).IsChain (G.Step α β)) (S : Finset V) :
    ∑ v ∈ S, G.degree (common P ps) v ≤
      2 * ∑ v ∈ S, G.degree P v + 2 * ps.length * β * G.cut S := by
  induction ps generalizing P with
  | nil =>
    simp only [common,List.length_nil,Nat.cast_zero,mul_zero,zero_mul,add_zero]
    linarith [show 0 ≤ ∑ v ∈ S, G.degree P v from sum_nonneg fun v _ => G.degree_nonneg P v]
  | cons Q qs ih =>
    obtain ⟨step,tail⟩ := List.isChain_cons_cons.mp h
    have deg := sum_le_sum (s := S) fun v _ => G.degree_refine P (common Q qs) v
    rw [sum_add_distrib] at deg
    rw [common,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith [ih tail,step.move.bound S]

/-- Keep only edges internal to a part of Q. -/
def internal (G : Network V E) (Q : V → V) (j : E → ℝ) (e : E) : ℝ :=
  if Q (G.src e) = Q (G.dst e) then j e else 0

theorem internal_sum (G : Network V E) (Q : V → V) (j : E → ℝ) (x : V) :
    ∑ v ∈ block Q x, G.net (G.internal Q j) v = 0 := by
  rw [net_sum]
  apply sum_eq_zero
  intro e _
  by_cases h : Q (G.src e) = Q (G.dst e) <;> simp [cross,internal,h]

omit [Fintype V] [Fintype E] in
theorem Bounded.internal {j : E → ℝ} {k : ℝ} (h : G.Bounded j k) (Q : V → V) :
    G.Bounded (G.internal Q j) k := by
  intro e
  unfold Network.internal
  split
  · exact h e
  rw [abs_zero]
  exact (abs_nonneg _).trans (h e)

omit [Fintype V] in
theorem Bounded.deleted {j : E → ℝ} {k : ℝ} (h : G.Bounded j k) (Q : V → V) (v : V) :
    |G.net j v - G.net (G.internal Q j) v| ≤ k * G.degree Q v := by
  rw [net,net,← sum_sub_distrib,degree,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  by_cases he : Q (G.src e) = Q (G.dst e)
  · simp [Network.internal,he]
  rw [Network.internal,ite_eq_right he,mul_zero,sub_zero,abs_mul,ite_eq_right he]
  rw [mul_left_comm k]
  exact mul_le_mul_of_nonneg_left (h e) (abs_nonneg _)

/-- Route a balanced difference between two consecutive spreads. -/
theorem route_level {d : V → ℝ} {L : ℝ} (ha : 1 ≤ α) (hb : 1 ≤ β)
    (chain : (P :: Q :: ps).IsChain (G.Step α β))
    (len : (ps.length : ℝ) + 1 ≤ L) (zero : Agrees Q d 0)
    (bound : ∀ v, |d v| ≤ 2 * G.degree (common P (Q :: ps)) v) :
    G.Routes d (16 * L * α * β) := by
  let k := 4 * L * β
  have lp : 1 ≤ L := by linarith [Nat.cast_nonneg (α := ℝ) ps.length]
  have k4 : 4 ≤ k := by unfold k; nlinarith
  have kp : 0 < k := by linarith
  have tests (S : Finset V) :
      |∑ v ∈ S, d v| ≤ k * G.cut S + ∑ v ∈ S, 4 * G.degree P v := by
    have b := (abs_sum_le_sum_abs d S).trans (sum_le_sum fun v _ => bound v)
    rw [← mul_sum] at b
    have h := suffix_bound chain S
    rw [List.length_cons,Nat.cast_add,Nat.cast_one] at h
    rw [← mul_sum]
    unfold k
    linarith [mul_le_mul_of_nonneg_right len
      (mul_nonneg (by linarith : 0 ≤ β) (G.cut_nonneg S))]
  obtain ⟨f,hf,slack⟩ := G.route_slack d (fun v => 4 * G.degree P v)
    (fun v => mul_nonneg (by norm_num) (G.degree_nonneg P v)) kp.le tests
  let j := G.internal Q f
  let r := fun v => (d v - G.net j v)/(2*k)
  have bal : Agrees Q r 0 := by
    intro x
    simp only [r,j,div_eq_mul_inv,← sum_mul,sum_sub_distrib,internal_sum,zero x,
      Pi.zero_apply,sum_const_zero,sub_zero,zero_mul]
  have small (v) : |r v| ≤ G.degree (refineBy P Q) v := by
    have a := G.degree_mono (P := refineBy P Q) (Q := P)
      (fun x y e => ((refine_eq _ _ x y).mp e).1) v
    have b := G.degree_mono (P := refineBy P Q) (Q := Q)
      (fun x y e => ((refine_eq _ _ x y).mp e).2) v
    unfold r
    rw [abs_div,abs_of_pos (show 0 < 2*k by positivity),div_le_iff₀ (by positivity)]
    refine (abs_sub_le (d v) (G.net f v) (G.net j v)).trans ?_
    refine (add_le_add (slack v) (hf.deleted Q v)).trans ?_
    linarith [mul_le_mul_of_nonneg_right k4 (G.degree_nonneg P v),
      mul_le_mul_of_nonneg_left a kp.le,mul_le_mul_of_nonneg_left b kp.le]
  obtain ⟨g,eq,hg⟩ := (List.isChain_cons_cons.mp chain).1.mix r bal small
  refine ⟨j + fun e => (2*k)*g e,?_,?_⟩
  · rw [net_add,net_smul,eq]
    ext v
    simp only [Pi.add_apply,r,mul_div_cancel₀ _ (show 2*k ≠ 0 by positivity)]
    ring
  have scaled : G.Bounded (fun e => (2*k)*g e) (2*k*α) := by
    intro e
    rw [abs_mul,abs_of_pos (show 0 < 2*k by positivity),mul_assoc (2*k)]
    exact mul_le_mul_of_nonneg_left (hg e) (by positivity)
  apply ((hf.internal Q).add scaled).mono
  have := mul_le_mul_of_nonneg_left ha kp.le
  unfold k at *
  linarith

end Network
end GraphAlgorithms.Congestion
