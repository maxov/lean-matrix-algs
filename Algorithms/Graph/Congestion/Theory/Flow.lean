import Algorithms.Graph.Congestion.Theory.Box

/-! Signed transshipment on an edge-indexed undirected multigraph.
An independent slack interval at each vertex models the part of a
demand that may be left behind by a pseudo-congestion-approximator. -/

noncomputable section
namespace GraphAlgorithms.Congestion
open Finset

structure Network (V E : Type) where
  src : E → V
  dst : E → V
  cap : E → ℝ
  nonneg : ∀ e, 0 ≤ cap e

namespace Network
variable {V E : Type} [DecidableEq V] (G : Network V E)

def column (e : E) (v : V) : ℝ :=
  (if G.src e = v then 1 else 0) - (if G.dst e = v then 1 else 0)

def cross (S : Finset V) (e : E) : ℝ :=
  (if G.src e ∈ S then 1 else 0) - (if G.dst e ∈ S then 1 else 0)

variable [Fintype E]

def cut (S : Finset V) : ℝ := ∑ e, |G.cross S e| * G.cap e

def net (f : E → ℝ) (v : V) : ℝ := ∑ e, G.column e v * f e

def Bounded (f : E → ℝ) (k : ℝ) : Prop := ∀ e, |f e| ≤ k * G.cap e

def Routes (d : V → ℝ) (k : ℝ) : Prop :=
  ∃ f, G.net f = d ∧ G.Bounded f k

theorem cut_nonneg (S : Finset V) : 0 ≤ G.cut S :=
  sum_nonneg fun e _ => mul_nonneg (abs_nonneg _) (G.nonneg e)

theorem net_sum (f : E → ℝ) (S : Finset V) :
    ∑ v ∈ S, G.net f v = ∑ e, G.cross S e * f e := by
  unfold net
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [← sum_mul]
  simp [column, cross, sum_sub_distrib]

theorem net_add (f g : E → ℝ) : G.net (f + g) = G.net f + G.net g := by
  ext v
  simp [net, mul_add, sum_add_distrib]

theorem net_smul (c : ℝ) (f : E → ℝ) :
    G.net (fun e => c * f e) = fun v => c * G.net f v := by
  ext v
  simp [net, mul_sum, mul_left_comm]

variable {G} {f g : E → ℝ} {k l : ℝ}

omit [DecidableEq V] [Fintype E] in
theorem Bounded.add (hf : G.Bounded f k) (hg : G.Bounded g l) : G.Bounded (f+g) (k+l) := by
  intro e
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf e) (hg e))

omit [DecidableEq V] [Fintype E] in
theorem Bounded.mono (hf : G.Bounded f k) (h : k ≤ l) : G.Bounded f l :=
  fun e => (hf e).trans (mul_le_mul_of_nonneg_right h (G.nonneg e))

theorem Bounded.cut_le (hf : G.Bounded f k) (S : Finset V) :
    |∑ v ∈ S, G.net f v| ≤ k * G.cut S := by
  rw [G.net_sum, cut, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rw [abs_mul, mul_left_comm k]
  exact mul_le_mul_of_nonneg_left (hf e) (abs_nonneg _)

variable [Fintype V] (G)

@[simp] theorem net_total (f : E → ℝ) : ∑ v, G.net f v = 0 := by
  simp [G.net_sum, cross]

@[simp] theorem cut_univ : G.cut univ = 0 := by simp [cut, cross]

/-- Max-flow/min-cut with vertex slack. No balance assumption is needed. -/
theorem route_slack (d w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (hk : 0 ≤ k)
    (test : ∀ S : Finset V, |∑ v ∈ S, d v| ≤ k * G.cut S + ∑ v ∈ S, w v) :
    ∃ f, G.Bounded f k ∧ ∀ v, |d v - G.net f v| ≤ w v := by
  let a : E ⊕ V → V → ℝ := Sum.elim G.column (fun x v => if x = v then 1 else 0)
  let u : E ⊕ V → ℝ := Sum.elim (fun e => k * G.cap e) w
  have hu : ∀ i, 0 ≤ u i := by
    rintro (e|v)
    · exact mul_nonneg hk (G.nonneg e)
    · exact hw v
  obtain ⟨z,p,bound,eq,sat⟩ := box_certificate a u hu d
  let j := fun e => z (.inl e)
  let r := fun v => z (.inr v)
  have hp (v : V) : p v = d v - (G.net j v + r v) := by
    rw [eq, Fintype.sum_sum_type]
    simp [a, net, j, r, ite_mul]
  have pe (e : E) : ∑ v, a (.inl e) v * p v = p (G.src e) - p (G.dst e) := by
    simp [a, column, sub_mul, ite_mul, sum_sub_distrib]
  have pv (x : V) : ∑ v, a (.inr x) v * p v = p x := by simp [a, ite_mul]
  have no (s : ℝ) (hs : |s| = 1) (x : V) : ¬ 0 < s * p x := by
    intro hx
    let S := univ.filter (fun v => 0 < s * p v)
    have mem (v : V) : v ∈ S ↔ 0 < s * p v := by simp [S]
    have edge : s * (∑ v ∈ S, G.net j v) = k * G.cut S := by
      rw [G.net_sum, cut, mul_sum, mul_sum]
      apply sum_congr rfl
      intro e _
      unfold cross
      by_cases h : G.src e ∈ S <;> by_cases h' : G.dst e ∈ S
      · simp [h,h']
      · have z' : s * j e = k * G.cap e := sat (.inl e) s hs (by
          rw [pe, mul_sub]
          exact sub_pos.mpr (lt_of_le_of_lt (le_of_not_gt (mt (mem _).2 h')) ((mem _).1 h)))
        simp [h,h',z']
      · have z' : -s * j e = k * G.cap e := sat (.inl e) (-s) (by rwa [abs_neg]) (by
          rw [pe, neg_mul, mul_sub]
          have := (mem _).1 h'
          have := le_of_not_gt (mt (mem _).2 h)
          linarith)
        simp [h,h',← z', neg_mul]
      · simp [h,h']
    have slack : s * (∑ v ∈ S, r v) = ∑ v ∈ S, w v := by
      rw [mul_sum]
      exact sum_congr rfl fun v hv => sat (.inr v) s hs (by rw [pv]; exact (mem v).1 hv)
    have pos : 0 < ∑ v ∈ S, s * p v :=
      sum_pos' (fun v hv => ((mem v).1 hv).le) ⟨x, (mem x).2 hx, hx⟩
    have upper : s * (∑ v ∈ S, d v) ≤ k * G.cut S + ∑ v ∈ S, w v :=
      (le_abs_self _).trans (by rw [abs_mul, hs, one_mul]; exact test S)
    simp_rw [hp] at pos
    rw [← mul_sum, sum_sub_distrib, sum_add_distrib, mul_sub, mul_add, edge, slack] at pos
    linarith
  refine ⟨j, fun e => bound (.inl e), fun v => ?_⟩
  have zero : p v = 0 := by linarith [no 1 (by simp) v, no (-1) (by simp) v]
  rw [show d v - G.net j v = r v by linarith [hp v]]
  exact bound (.inr v)

theorem routes_iff (d : V → ℝ) (hk : 0 ≤ k) :
    G.Routes d k ↔ ∀ S : Finset V, |∑ v ∈ S, d v| ≤ k * G.cut S := by
  constructor
  · rintro ⟨f, rfl, hf⟩
    exact hf.cut_le
  intro h
  obtain ⟨f,hf,eq⟩ := G.route_slack d (fun _ => 0) (by simp) hk (by simpa using h)
  exact ⟨f, funext fun v => (sub_eq_zero.mp (abs_nonpos_iff.mp (eq v))).symm, hf⟩

end Network
end GraphAlgorithms.Congestion
