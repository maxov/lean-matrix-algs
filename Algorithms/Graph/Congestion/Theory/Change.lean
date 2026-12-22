import Algorithms.Graph.Congestion.Theory.Split

/-! Boundary costs of splitting a partition or extracting a set as a new part. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset

variable {V E : Type} [DecidableEq V] [Fintype E] (G : Network V E)

def incident (S : Finset V) := G.degree (label fun v => decide (v ∈ S))

theorem incident_nonneg (S : Finset V) (v : V) : 0 ≤ G.incident S v :=
  G.degree_nonneg _ v

theorem incident_total [Fintype V] (S : Finset V) :
    ∑ v, G.incident S v = 2 * G.cut S := by
  rw [incident,degree_sum,cut,mul_sum]
  apply sum_congr rfl
  intro e _
  by_cases h : G.src e ∈ S <;> by_cases k : G.dst e ∈ S <;>
    simp [label_eq,cross,h,k,two_mul]

theorem degree_split (Q : V → V) (S : Finset V) (v : V) :
    G.degree (label (splitKey Q S)) v ≤ G.degree Q v + G.incident S v := by
  refine le_trans (G.degree_mono (P := refineBy Q (label (fun x => decide (x ∈ S)))) ?_ v)
    (G.degree_refine _ _ v)
  intro x y
  simp [refine_eq,label_eq,splitKey]

theorem degree_merge (Q : V → V) (S : Finset V) (v : V) :
    G.degree (label (mergeKey Q S)) v ≤
      (if v ∈ S then 0 else G.degree Q v) + G.incident S v := by
  by_cases h : v ∈ S
  · rw [ite_eq_left h, zero_add]
    apply sum_le_sum
    intro e _
    have hn := mul_nonneg (abs_nonneg (G.column e v)) (G.nonneg e)
    by_cases a : G.src e ∈ S <;> by_cases b : G.dst e ∈ S <;>
      simp [label_eq, mergeKey, a, b]
    have s : G.src e ≠ v := by grind
    have t : G.dst e ≠ v := by grind
    simp [column,s,t]
  rw [ite_eq_right h]
  refine le_trans (G.degree_mono (P := label (splitKey Q S)) ?_ v) (G.degree_split _ _ _)
  intro x y
  simp [label_eq,splitKey,mergeKey]
  grind

theorem degree_gap (unit : ∀ e, 1 ≤ G.cap e) (Q : V → V) (v : V) :
    G.degree Q v = 0 ∨ 1 ≤ G.degree Q v := by
  classical
  apply sum_gap
  intro e
  unfold column
  split_ifs <;> simp [unit]

variable [Fintype V]

theorem degree_total_le (Q : V → V) : ∑ v, G.degree Q v ≤ 2 * ∑ e, G.cap e := by
  rw [degree_sum,mul_sum]
  apply sum_le_sum
  intro e _
  simp only [mem_univ,ite_true]
  split <;> linarith [G.nonneg e]

/-- Scalar objective for a reference partition search with fixed previous
partition P. The first term penalizes new boundary edges. -/
def score (b : ℕ) (P Q : V → V) : ℝ :=
  2*b * (∑ v, G.degree Q v) + potential b Q (G.degree P + G.degree Q)

theorem score_change (b : ℕ) (P R : V → V) (u : V → ℝ) (S : Finset V)
    (h : ∀ v, G.degree R v ≤ u v + G.incident S v) :
    G.score b P R ≤ 2*b * (∑ v, u v) + potential b R (G.degree P + u) + 6*b * G.cut S := by
  have deg := sum_le_sum (s := univ) fun v _ => h v
  rw [sum_add_distrib,incident_total] at deg
  have pot := potential_growth b R (w := G.degree P + u) (u := G.degree P + G.degree R)
    (t := G.incident S) (fun v => by simp only [Pi.add_apply]; linarith [h v])
    (G.incident_nonneg S)
  rw [incident_total] at pot
  unfold score
  linarith [mul_le_mul_of_nonneg_left deg (by positivity : 0 ≤ (b:ℝ))]

end GraphAlgorithms.Congestion.Network
