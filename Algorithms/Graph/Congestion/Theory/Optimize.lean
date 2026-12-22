import Algorithms.Graph.Congestion.Theory.Absorb
import Algorithms.Graph.Congestion.Theory.Hierarchy

/-! An independent reference construction for the partition step of
Li–Rao–Wang. Global minimization is finite but may enumerate exponentially
many partitions. It gives an unconditional quality guarantee. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] {G : Network V E}
  {P Q : V → V} {b : ℕ}

theorem mixes_of_min (unit : ∀ e, 1 ≤ G.cap e) (size : 4 * ∑ e, G.cap e < 2^b)
    (best : ∀ R, G.score b P Q ≤ G.score b P R) : G.Mixes P Q (12*b) := by
  intro d bal bd
  apply (G.routes_iff _ (by positivity)).mpr
  intro S
  let w := G.degree P + G.degree Q
  have gap (v : V) : w v = 0 ∨ 1 ≤ w v := by
    simp only [w,Pi.add_apply]
    have := G.degree_gap unit P v
    have := G.degree_gap unit Q v
    grind
  have top : ∑ v, w v < 2^b := by
    simp only [w,Pi.add_apply,sum_add_distrib]
    linarith [G.degree_total_le P, G.degree_total_le Q]
  have small (v : V) : |d v| ≤ w v := (bd v).trans (G.degree_refine P Q v)
  have pay := potential_split S gap top bal small
  have h := (best _).trans (G.score_change b P _ _ S (G.degree_split Q S))
  rw [potential_label, score] at h
  unfold w at pay
  linarith

theorem transfer_of_cuts {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ S : Finset V, 2 * (∑ v ∈ S, G.degree Q v) ≤
      (∑ v ∈ S, G.degree P v) + 2 * β * G.cut S) : G.Transfer P Q β := by
  let w := fun v => (1/2) * G.degree P v
  have nn (v : V) : 0 ≤ w v := mul_nonneg (by norm_num) (G.degree_nonneg P v)
  have bound (S : Finset V) :
      ∑ v ∈ S, G.degree Q v ≤ β * G.cut S + ∑ v ∈ S, w v := by
    unfold w
    rw [← mul_sum]
    linarith [h S]
  obtain ⟨r,hr,route⟩ := absorbs_of_cuts (G.degree_nonneg Q) nn hβ bound
  refine ⟨r,fun v => ⟨(hr v).1,?_⟩,route⟩
  have := (hr v).2
  unfold w at this
  linarith

theorem transfer_of_min (pos : 0 < b) (best : ∀ R, G.score b P Q ≤ G.score b P R) :
    G.Transfer P Q 3 := by
  apply transfer_of_cuts (by norm_num)
  intro S
  let u := fun v => if v ∈ S then 0 else G.degree Q v
  have le (v : V) : 0 ≤ u v ∧ u v ≤ G.degree Q v := by
    unfold u
    have := G.degree_nonneg Q v
    split <;> grind
  have eq : (∑ v, u v) + (∑ v ∈ S, G.degree Q v) = ∑ v, G.degree Q v := by
    rw [← univ_inter S, ← sum_ite_mem, ← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    unfold u
    split <;> simp
  have h := (best _).trans (G.score_change b P _ u S (G.degree_merge Q S))
  rw [score,potential_label] at h
  have merge := potential_merge b Q S (w := G.degree P + u)
    (fun v => add_nonneg (G.degree_nonneg P v) (le v).1)
  have cost : ∑ v ∈ S, (G.degree P + u) v = ∑ v ∈ S, G.degree P v := by
    exact sum_congr rfl fun v hv => by simp [u,hv]
  rw [cost] at merge
  have mono : potential b Q (G.degree P + u) ≤ potential b Q (G.degree P + G.degree Q) := by
    simpa using potential_growth b Q (w := G.degree P + G.degree Q)
      (u := G.degree P + u) (t := fun _ => 0)
      (fun v => by simp [le v]) (by simp)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (b:ℝ))
  linarith [congrArg (fun x => (b:ℝ)*x) eq]

variable (G)

/-- A finite reference choice of the next partition. -/
theorem exists_step (P : V → V) (pos : 0 < b) (unit : ∀ e, 1 ≤ G.cap e)
    (size : 4 * ∑ e, G.cap e < 2^b) : ∃ Q, G.Step (12*b) 3 P Q := by
  obtain ⟨Q,_,h⟩ := univ.exists_min_image (G.score b P) ⟨P,mem_univ _⟩
  exact ⟨Q,mixes_of_min unit size (fun R => h R (mem_univ R)),
    transfer_of_min pos (fun R => h R (mem_univ R))⟩

theorem exists_chain (P : V → V) (pos : 0 < b) (unit : ∀ e, 1 ≤ G.cap e)
    (size : 4 * ∑ e, G.cap e < 2^b) (n : ℕ) :
    ∃ ps : List (V → V), ps.length = n ∧ (P :: ps).IsChain (G.Step (12*b) 3) := by
  induction n generalizing P with
  | zero => exact ⟨[],rfl,by simp⟩
  | succ n ih =>
    obtain ⟨Q,h⟩ := G.exists_step P pos unit size
    obtain ⟨ps,len,chain⟩ := ih Q
    exact ⟨Q :: ps, by simp [len], List.isChain_cons_cons.mpr ⟨h,chain⟩⟩

/-- Unconditional existence of a fixed family with logarithmically many
levels and cubic logarithmic quality, for b bits of total capacity. -/
theorem exists_approximator (pos : 0 < b) (unit : ∀ e, 1 ≤ G.cap e)
    (size : 4 * ∑ e, G.cap e < 2^b) :
    ∃ ps : List (V → V), ps.length = b ∧
      ∀ d, (∀ R ∈ levels id ps, G.Tests R d) → G.Routes d (quality (b+1) (12*b) 3) := by
  obtain ⟨ps,len,h⟩ := G.exists_chain id pos unit size b
  have closed := closed_of_length h unit (by
    rw [len]
    linarith [G.degree_total_le id, show 0 ≤ ∑ e, G.cap e from sum_nonneg fun e _ => G.nonneg e])
  refine ⟨ps,len,fun d tests => ?_⟩
  have hb : 1 ≤ (b:ℝ) := by exact_mod_cast pos
  simpa [len] using approximator (by linarith) (by norm_num) h closed tests

end GraphAlgorithms.Congestion.Network
