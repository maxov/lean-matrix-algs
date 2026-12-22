import Algorithms.Laplacian.Elimination.Theory.LogarithmicSplit

/-! Exponential work tail for adaptive pivot degrees. A large degree can
occur at any step, but no pivot ever sees more than the copy budget. -/
namespace GraphAlgorithms.Elim
open MatrixAlgorithms (Vec)
noncomputable section
open Finset MGF
variable {n m M r k : ℕ} {V : Finset (Fin n)} {a : Store n}

private theorem exp_small {x : ℝ} (nn : 0 ≤ x) (half : x ≤ 1/2) :
    Real.exp x ≤ 1 + 2*x := by
  have u := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at u
  apply le_of_mul_le_mul_right _ (show 0 < 1-x by linarith)
  nlinarith only [u,mul_nonneg nn (sub_nonneg.mpr half)]

private theorem degree_mgf (L : Bag n) (le : L.length ≤ M) (pos : 0 < M) (ne : V.Nonempty) :
    (∑ i ∈ V, Real.exp (degree L i / (2*(M:ℝ)))) / V.card ≤ 1 + 3 / V.card := by
  have h (i : Fin n) : Real.exp (degree L i / (2*(M:ℝ))) ≤ 1 + degree L i / (M:ℝ) := by
    have small : degree L i ≤ M := (List.length_filter_le _ _).trans le
    have half : (degree L i:ℝ) / (2*M) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [show (degree L i:ℝ) ≤ M by exact_mod_cast small]
    exact (exp_small (by positivity) half).trans_eq (by field_simp)
  have card : 0 < (V.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  rw [div_le_iff₀ card]
  refine (sum_le_sum fun i _ => h i).trans ?_
  have hand : (∑ i ∈ V, (degree L i:ℝ)) ≤ 2*M := by
    exact_mod_cast (handshake L V).trans (Nat.mul_le_mul_left 2 le)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_div,add_mul,
    div_mul_cancel₀ _ card.ne',one_mul]
  exact add_le_add le_rfl ((div_le_iff₀ (by positivity)).mpr (by linarith))

def workExp (M : ℕ) (z : Store n) := Real.exp (z.draws / (2*(M:ℝ)))

theorem draws_mgf (le : a.edges.length ≤ M) (pos : 0 < M) (V : Finset (Fin n)) :
    Elim.run V a (workExp M) ≤ growth V.card * workExp M a := by
  induction V using Finset.strongInductionOn generalizing a with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl|ne
    · simp [run_empty,growth,harmonic]
    let c := growth (V.card-1) * workExp M a
    have cp : 0 ≤ c := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    rw [unfold_run ne]
    refine le_trans (b := (∑ i ∈ V, c * Real.exp (degree a.edges i / (2*(M:ℝ)))) / V.card) ?_ ?_
    · refine div_le_div_of_nonneg_right (sum_le_sum fun i hi => ?_) (Nat.cast_nonneg _)
      refine le_trans (Moment.mono (weights_pos a.edges i) ?_)
        (Moment.const (weights_pos a.edges i) _).le
      intro t
      refine (ih _ (erase_ssubset hi) (Incidence.step_size le i t)).trans_eq ?_
      simp only [c,workExp,Store.step,Nat.cast_add,card_erase_of_mem hi,add_div,
        Real.exp_add,mul_assoc]
    rw [← mul_sum,mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left (degree_mgf a.edges le pos ne) cp).trans ?_
    unfold c
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (growth_step (card_pos.mpr ne)) (Real.exp_pos _).le

def drawLimit (n m r k : ℕ) := 8 * ((m+n)*r+1) * levels n k

theorem draws_tail_nonneg (G : Graph n m) (d : Vec n) (nn : ∀ i, 0 ≤ d i)
    (hr : 0 < r) (hk : 0 < k) :
    Elim.run (active n) (setupNonneg G d nn r hr)
      (fun z => failureIndicator (z.draws ≤ drawLimit n m r k)) ≤ 1 / (k:ℝ) := by
  let M := (m+n)*r+1
  let a := setupNonneg G d nn r hr
  have mp : 0 < M := Nat.succ_pos _
  have le : a.edges.length ≤ M :=
    (split_size (GraphAlgorithms.Schur.grounded G d nn) r hr).trans (Nat.le_succ _)
  let f := fun z : Store (n+1) => failureIndicator (z.draws ≤ drawLimit n m r k)
  have cap (z : Store (n+1)) : Real.exp (4 * levels n k) * f z ≤ workExp M z := by
    unfold f failureIndicator workExp
    split
    · rw [mul_zero]; exact (Real.exp_pos _).le
    next h =>
      rw [mul_one,Real.exp_le_exp,le_div_iff₀ (by positivity)]
      have big : (8:ℝ) * M * levels n k ≤ z.draws := by
        exact_mod_cast (not_le.mp h).le
      linarith only [big]
  have bound := (run_mono (V := active n) (s := a) (fun z _ => cap z)).trans
    (draws_mgf le mp _)
  rw [run_scale,active_card,show workExp M a = 1 by simp [workExp,a,setupNonneg,initial],mul_one] at bound
  have ek : (k:ℝ) ≤ Real.exp (levels n k) := by
    have e := levels_exp 1 k
    rw [Nat.cast_one] at e
    have lk : levels 1 k ≤ levels n k := by simp [levels]
    exact (show (k:ℝ) ≤ 2*1*k by linarith [(Nat.cast_nonneg (α := ℝ) k)]).trans
      (e.trans (Real.exp_le_exp.mpr (by exact_mod_cast lk)))
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (Real.exp_pos (4 * levels n k))
  rw [← mul_assoc,mul_one]
  refine (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left ek (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [levels_harmonic n k]

theorem draws_tail (G : Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i)
    (hr : 0 < r) (hk : 0 < k) :
    Elim.run (active n) (setup G d pos r hr)
      (fun z => failureIndicator (z.draws ≤ drawLimit n m r k)) ≤ 1 / (k:ℝ) :=
  draws_tail_nonneg G d (fun i => (pos i).le) hr hk

end
end GraphAlgorithms.Elim
