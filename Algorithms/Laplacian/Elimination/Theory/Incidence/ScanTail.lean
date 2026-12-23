import Algorithms.Laplacian.Elimination.Theory.Incidence.Adaptive
import Algorithms.Laplacian.Elimination.Theory.Incidence.Scan

/-! Exponential tail for the adaptive total number of skipped endpoints.
Each single draw costs at most M and has conditional mean at most one.
Subtract twice the actual draw count in the exponential potential. -/
namespace GraphAlgorithms.Elim.Incidence
open MatrixAlgorithms (Vec)
open Finset
noncomputable section
variable {n M m k r q : ℕ} {a : Store (n+1)} {v : Fin q → Fin (n+1)}

private theorem linear_exp {x : ℝ} (nn : 0 ≤ x) (half : x ≤ 1/2) :
    Real.exp x ≤ 1 + 2*x := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
  apply le_of_mul_le_mul_right _ (show 0 < 1-x by linarith)
  nlinarith only [h,mul_nonneg nn (sub_nonneg.mpr half)]

def cappedCost (limit : ℕ) (u : Vec n) (t : Tape n) :=
  ∑ i, min (Quantile.skips u (t i).1) limit

theorem capped_le (limit : ℕ) (u : Vec n) (t : Tape n) :
    cappedCost limit u t ≤ Quantile.scanCost u t :=
  sum_le_sum fun _ _ => min_le_left _ _

def shortCost (u : Vec n) (t : Tape n) := cappedCost (6*(n.sqrt+1)) u t

theorem capped_exp (u : Vec n) (hu : ∀ i, 0 < u i) {C : ℝ}
    (limit : ℕ) (pos : 0 < C) (le : ∀ i, (↑(min (Quantile.skips u i) limit):ℝ) ≤ C) :
    ∑ t, prob u t * Real.exp ((cappedCost limit u t : ℝ)/(2*C)) ≤ Real.exp (n/C) := by
  classical
  let f (p : Pair n) := CliqueSample.mass u p.1 p.2 *
    Real.exp ((min (Quantile.skips u p.1) limit:ℕ)/(2*C))
  have single (i : Fin n) : ∑ p, f p ≤ Real.exp (1/C) := by
    have hn := Nat.zero_lt_of_lt i.isLt
    rw [Fintype.sum_prod_type]
    have bound (j : Fin n) : Real.exp ((min (Quantile.skips u j) limit:ℕ)/(2*C)) ≤
        1 + Quantile.skips u j / C := by
      have lim := le j
      refine (linear_exp (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith))).trans ?_
      have le' : (↑(min (Quantile.skips u j) limit):ℝ) ≤ Quantile.skips u j :=
        Nat.cast_le.mpr (min_le_left _ _)
      field_simp
      linarith
    have step (j : Fin n) :
        ∑ k, f (j,k) ≤ ∑ k, (CliqueSample.mass u j k +
          CliqueSample.mass u j k * (Quantile.skips u j:ℝ)/C) := by
      refine sum_le_sum fun k _ => (mul_le_mul_of_nonneg_left (bound j)
        ((CliqueSample.distribution u hn hu).1 j k)).trans_eq ?_
      ring
    refine (sum_le_sum fun j _ => step j).trans ?_
    simp only [sum_add_distrib,← sum_div,← sum_mul,(CliqueSample.distribution u hn hu).2]
    have eq (j : Fin n) : ∑ k, CliqueSample.mass u j k = u j / CliqueSample.total u := by
      simp only [CliqueSample.mass,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [mul_div_cancel₀ _ (by exact_mod_cast hn.ne')]
    simp_rw [eq]
    rw [add_comm]
    exact (add_le_add_left (div_le_div_of_nonneg_right (Quantile.expected_skips u hu hn)
      pos.le) 1).trans (Real.add_one_le_exp _)
  have eq (t : Tape n) :
      prob u t * Real.exp ((cappedCost limit u t:ℝ)/(2*C)) = ∏ i, f (t i) := by
    simp only [f,prod_mul_distrib,prob,cappedCost,Nat.cast_sum,sum_div,Real.exp_sum]
  simp_rw [eq]
  rw [← Fintype.prod_sum (fun (_ : Fin n) p => f p)]
  rw [prod_const,card_univ,Fintype.card_fin]
  by_cases hn : 0 < n
  case neg => simp [Nat.eq_zero_of_not_pos hn]
  have nn : 0 ≤ ∑ p, f p := sum_nonneg fun p _ =>
    mul_nonneg ((CliqueSample.distribution u hn hu).1 p.1 p.2) (Real.exp_pos _).le
  refine (pow_le_pow_left₀ nn (single ⟨0,hn⟩) n).trans_eq ?_
  rw [← Real.exp_natCast_mul]
  congr 1
  ring

private theorem batch_exp (u : Vec n) (hu : ∀ i, 0 < u i) {C : ℝ}
    (pos : 0 < C) (le : (n:ℝ) ≤ C) :
    ∑ t, prob u t * Real.exp ((Quantile.scanCost u t : ℝ)/(2*C)) ≤ Real.exp (n/C) := by
  classical
  have small (i : Fin n) : Quantile.skips u i ≤ n := (card_filter_le ..).trans (by simp)
  simpa only [cappedCost,Quantile.scanCost,fun i => min_eq_left (small i)] using
    capped_exp u hu n pos (fun _ => (Nat.cast_le.mpr (min_le_right _ _)).trans le)

variable (B : Bins)

private def potential (w : Supply (n+1) M) (v : Fin q → Fin (n+1)) (hq : q ≤ n+1)
    (a : Store (n+1)) (le : a.edges.length ≤ M) : ℝ :=
  ((scans w v hq a le:ℝ) - 2*((follow w v hq a le).draws - (a.draws:ℝ))) / (2*(M+1:ℝ))

private theorem scan_mgf (inj : Function.Injective v) (hq : q ≤ n+1)
    (le : a.edges.length ≤ M) (f : Supply (n+1) M → ℝ) (c : ℝ)
    (h : ∀ w, f w ≤ Real.exp (c + potential w v hq a le)) :
    average B v hq a le f ≤ Real.exp c := by
  induction q generalizing a f c with
  | zero => simpa [average,potential,scans,follow] using h blank
  | succ q ih =>
    rw [average,div_le_iff₀ (by positivity)]
    have bound (i : Fin (q+1)) :
        ∑ t, prob (weights a.edges (v i)) t *
          average B (v ∘ Pool.remove i) (Nat.le_of_succ_le hq)
            (a.step (v i) t) (step_size le (v i) t)
            (fun w => f (prepend (a := a) B w hq i (v i) t)) ≤ Real.exp c := by
      let C := (M:ℝ)+1
      let d := degree a.edges (v i)
      let W := weights a.edges (v i)
      have cap := fits (v i) le
      have localExp := batch_exp W (weights_pos _ _) (by unfold C; positivity : 0 < C)
        ((Nat.cast_le.mpr cap).trans (le_add_of_nonneg_right zero_le_one))
      have step := mul_le_mul_of_nonneg_left localExp (Real.exp_pos (c - d/C)).le
      rw [← Real.exp_add,sub_add_cancel,Finset.mul_sum] at step
      refine (sum_le_sum ?_).trans step
      intro t _
      rw [mul_left_comm,← Real.exp_add]
      refine mul_le_mul_of_nonneg_left
        (ih (inj.comp (Pool.remove_inj i)) _ _ _ _ ?_) (prob_nonneg _ (weights_pos _ _) _)
      intro w
      refine (h _).trans_eq (congrArg Real.exp ?_)
      unfold potential
      rw [scans_prepend B w inj,follow_prepend B w inj,Nat.cast_add]
      simp only [Store.step,Nat.cast_add,d,W,C]
      field_simp
      ring
    refine (sum_le_sum (fun i _ => bound i)).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

theorem scan_tail_from (initial : a.draws = 0) (size : a.edges.length ≤ M) (hk : 0 < k) :
    average B Fin.succ (Nat.le_succ n) a size (fun u => failureIndicator
      (scans u Fin.succ (Nat.le_succ n) a size ≤ 2*(follow u Fin.succ (Nat.le_succ n) a size).draws + 2*(M+1)*levels n k)) ≤
      1 / (k:ℝ) := by
  refine (scan_mgf B (Fin.succ_injective n) _ _ _ (-(levels n k:ℝ)) ?_).trans ?_
  · intro u
    unfold failureIndicator
    split
    · exact (Real.exp_pos _).le
    next h =>
      apply Real.one_le_exp_iff.mpr
      rw [add_comm,← sub_eq_add_neg,sub_nonneg]
      change (levels n k:ℝ) ≤ ((scans u Fin.succ (Nat.le_succ n) a size:ℝ) -
        2*((follow u Fin.succ (Nat.le_succ n) a size).draws - (a.draws:ℝ))) / (2*((M:ℕ)+1:ℝ))
      rw [le_div_iff₀ (by positivity),initial,Nat.cast_zero]
      have z : 2*((follow u Fin.succ (Nat.le_succ n) a size).draws:ℝ) +
          2*(((M:ℕ):ℝ)+1)*levels n k ≤ scans u Fin.succ (Nat.le_succ n) a size := by exact_mod_cast (not_le.mp h).le
      linarith only [z]
  rw [Real.exp_neg,← one_div]
  have e := levels_exp 1 k
  rw [Nat.cast_one] at e
  have lk : levels 1 k ≤ levels n k := by simp [levels]
  exact one_div_le_one_div_of_le (by positivity)
    ((show (k:ℝ) ≤ 2*1*k by linarith [(Nat.cast_nonneg (α := ℝ) k)]).trans
      (e.trans (Real.exp_le_exp.mpr (by exact_mod_cast lk))))

theorem scan_tail (G : Graph n m) (hr : 0 < r) (hk : 0 < k) :
    lapTrial B G hr (fun u => failureIndicator
      (lapScans G hr u ≤ 2*(lapOutcome G hr u).draws + 2*((m+n)*r+1)*levels n k)) ≤
      1 / (k:ℝ) := by
  exact scan_tail_from B rfl _ hk

theorem joint_scans (initial : a.draws = 0) (size : a.edges.length ≤ (m+n)*r)
    (hk : 0 < k) (P : Store (n+1) → Prop)
    (joint : average B Fin.succ (Nat.le_succ n) a size (fun u => failureIndicator
      (P (follow u Fin.succ (Nat.le_succ n) a size) ∧
        (follow u Fin.succ (Nat.le_succ n) a size).draws ≤ drawLimit n m r k)) ≤ 2 / (k:ℝ))
    (event : Supply (n+1) ((m+n)*r) → Prop)
    (success : ∀ u, P (follow u Fin.succ (Nat.le_succ n) a size) →
      (follow u Fin.succ (Nat.le_succ n) a size).draws ≤ drawLimit n m r k →
      scans u Fin.succ (Nat.le_succ n) a size ≤ 3 * drawLimit n m r k → event u) :
    average B Fin.succ (Nat.le_succ n) a size (fun u => failureIndicator (event u)) ≤ 3 / (k:ℝ) := by
  have bound := add_le_add joint (scan_tail_from B initial size hk)
  rw [← average_add] at bound
  refine (average_mono B _ _ ?_).trans (bound.trans_eq (by ring))
  intro t
  have imp : (P (follow t Fin.succ (Nat.le_succ n) a size) ∧
      (follow t Fin.succ (Nat.le_succ n) a size).draws ≤ drawLimit n m r k) → scans t Fin.succ (Nat.le_succ n) a size ≤ 2*(follow t Fin.succ (Nat.le_succ n) a size).draws +
      2*((m+n)*r+1)*levels n k → event t := by
    intro h le
    apply success _ h.1 h.2
    have late := h.2
    unfold drawLimit at late ⊢
    rw [mul_assoc 8] at late ⊢
    rw [mul_assoc 2 _ (levels n k)] at le
    omega
  unfold failureIndicator
  split_ifs <;> first | norm_num1; done | grind

theorem lap_fast (G : Graph n m) (hr : 0 < r) {ε : ℝ} (he : 0 < ε) (half : ε ≤ 1/2)
    (hk : 0 < k) (copies : 16 * (4 * (levels n k : ℝ) / ε)^2 ≤ r)
    (event : LapTape n m r → Prop)
    (success : ∀ u, Spectral G ε (lapOutcome G hr u) →
      (lapOutcome G hr u).draws ≤ drawLimit n m r k →
      lapScans G hr u ≤ 3 * drawLimit n m r k → event u) :
    lapTrial B G hr (fun u => failureIndicator (event u)) ≤ 3 / (k:ℝ) := by
  let good (t : LapTape n m r) :=
    Spectral G ε (lapOutcome G hr t) ∧ (lapOutcome G hr t).draws ≤ drawLimit n m r k
  have joint := lap_joint B G hr he half hk copies good (fun _ h e => ⟨h,e⟩)
  exact joint_scans B rfl _ hk (Spectral G ε) joint event success

end
end GraphAlgorithms.Elim.Incidence
