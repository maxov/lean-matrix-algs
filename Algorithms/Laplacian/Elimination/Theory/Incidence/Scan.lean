import Algorithms.Laplacian.Sampling.Quantile.Theory.Bucket
import Algorithms.Laplacian.Elimination.Theory.Incidence.Laplacian

/-! Charge scans to the same random elimination that produced the factor.
Each batch has expected scan cost at most its number of draws conditional
on the whole elimination history. -/
namespace GraphAlgorithms.Elim.Incidence
open Finset
noncomputable section
variable {n M q : ℕ} {a : Store (n+1)} {v : Fin q → Fin (n+1)}

def scans (w : Supply (n+1) M) : {q : ℕ} → (Fin q → Fin (n+1)) → q ≤ n+1 →
    (a : Store (n+1)) → a.edges.length ≤ M → ℕ
  | 0, _, _, _, _ => 0
  | _+1, v, hq, a, le =>
    let i := slot w hq
    let k := v i
    let t := pairs w k le
    Quantile.scanCost (weights a.edges k) t +
      scans w (v ∘ Pool.remove i) (Nat.le_of_succ_le hq) (a.step k t) (step_size le k t)

def scanTail (w : Supply (n+1) M) {v : Fin (q+1) → Fin (n+1)}
    (hq : q+1 ≤ n+1) (le : a.edges.length ≤ M) (i : Fin (q+1))
    (t : Tape (degree a.edges (v i))) :=
  Quantile.scanCost (weights a.edges (v i)) t +
    scans w (v ∘ Pool.remove i) (Nat.le_of_succ_le hq) (a.step (v i) t)
      (step_size le (v i) t)

theorem expand_scans (w : Supply (n+1) M) (v : Fin (q+1) → Fin (n+1))
    (hq : q+1 ≤ n+1) (le : a.edges.length ≤ M) :
    scans w v hq a le = scanTail w (v := v) hq le (slot w hq) (pairs w (v (slot w hq)) le) := by
  rw [scans]
  rfl

theorem scans_congr (w w' : Supply (n+1) M) (hq : q ≤ n+1) (le : a.edges.length ≤ M)
    (h : ∀ j : Fin (n+1), j.val < q → w.pick j = w'.pick j)
    (rows : ∀ j, w.u (v j) = w'.u (v j) ∧ w.v (v j) = w'.v (v j)) :
    scans w v hq a le = scans w' v hq a le := by
  induction q generalizing a with
  | zero => rfl
  | succ q ih =>
    have eq : slot w hq = slot w' hq := by
      apply Fin.ext
      exact congrArg (fun u : Ticket => Pool.index (q+1) u.val) (h ⟨q,hq⟩ (Nat.lt_succ_self q))
    let i := slot w' hq
    have same : pairs w (v i) le = pairs w' (v i) le := by
      let pick (u y : Fin M → Ticket) : Tape (degree a.edges (v i)) :=
        (request a.edges (v i) (fun j => (u (j.castLE (fits _ le))).val)
          (fun j => (y (j.castLE (fits _ le))).val)
          (fun _ => (u _).property) (fun _ => (y _).property)).input.pairs
      exact congrArg₂ pick (rows i).1 (rows i).2
    rw [expand_scans,expand_scans,eq,same,scanTail,scanTail]
    apply congrArg (Nat.add _)
    exact (ih _ _ (fun j hj => h j (by omega)) (fun j => rows (Pool.remove i j)))

variable (B : Bins)

theorem scans_prepend (w : Supply (n+1) M) {v : Fin (q+1) → Fin (n+1)}
    (inj : Function.Injective v) (hq : q+1 ≤ n+1) (le : a.edges.length ≤ M)
    (i : Fin (q+1)) (t : Tape (degree a.edges (v i))) :
    scans (prepend (a := a) B w hq i (v i) t) v hq a le =
      Quantile.scanCost (weights a.edges (v i)) t +
        scans w (v ∘ Pool.remove i) (Nat.le_of_succ_le hq) (a.step (v i) t)
          (step_size le (v i) t) := by
  rw [expand_scans,slot_prepend,pairs_prepend,scanTail]
  apply congrArg (Nat.add _)
  apply scans_congr
  · intro j hj
    have ne : j ≠ ⟨q,hq⟩ := fun he => hj.ne (congrArg Fin.val he)
    exact Function.update_of_ne ne _ _
  intro j
  have ne := mt (@inj (Pool.remove i j) i) (Pool.remove_ne i j)
  exact ⟨Function.update_of_ne ne _ _,Function.update_of_ne ne _ _⟩

theorem scan_average (inj : Function.Injective v) (hq : q ≤ n+1) (le : a.edges.length ≤ M)
    (f : Supply (n+1) M → ℝ) (g : Store (n+1) → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (bound : ∀ w, f w ≤ g (follow w v hq a le) + c * scans w v hq a le) :
    average B v hq a le f ≤
      Elim.run (univ.image v) a (fun z => g z + c * ((z.draws:ℝ) - a.draws)) := by
  induction q generalizing a f g with
  | zero =>
    rw [show univ.image v = ∅ by ext; simp,run_empty]
    simpa [follow,scans,average] using bound blank
  | succ q ih =>
    have ne : (univ.image v).Nonempty := ⟨v 0,mem_image.mpr ⟨0,mem_univ _,rfl⟩⟩
    rw [average,unfold_run ne,card_image_of_injective _ inj,card_univ,Fintype.card_fin,
      sum_image (inj.injOn)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine sum_le_sum fun i _ => ?_
    rw [erase_pool inj]
    let k := v i
    let W := weights a.edges k
    let R := fun t : Tape (degree a.edges k) => Elim.run (univ.image (v ∘ Pool.remove i))
      (a.step k t) (fun z => g z + c * ((z.draws:ℝ) - a.draws))
    let extra (t : Tape (degree a.edges k)) :=
      c * ((Quantile.scanCost W t:ℝ) - degree a.edges k)
    refine le_trans (b := ∑ t, prob W t * (extra t + R t)) ?_ ?_
    · refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_
        (prob_nonneg _ (weights_pos _ _) _)
      let G := fun z => g z + c * Quantile.scanCost W t
      refine (ih (a := a.step k t) (inj.comp (Pool.remove_inj i)) _ _ _ G ?_).trans_eq ?_
      · intro w
        have h := bound (prepend (a := a) B w hq i k t)
        rw [follow_prepend B w inj,scans_prepend B w inj,Nat.cast_add,mul_add,← add_assoc] at h
        exact h
      unfold R
      rw [show ∀ x : ℝ, extra t + x = extra t + 1 * x from fun x => by ring,← affine]
      congr 1
      funext z
      unfold G extra
      simp only [Store.step,Nat.cast_add]
      ring
    simp only [mul_add, sum_add_distrib]
    apply add_le_of_nonpos_left
    have h := Quantile.batch_mean W (weights_pos _ _)
    simp only [extra,mul_sub,← mul_assoc]
    rw [sum_sub_distrib,← sum_mul,← sum_mul]
    have norm := prob_sum W (weights_pos _ _)
    rw [norm,one_mul]
    exact sub_nonpos.mpr (by simpa [mul_assoc,mul_left_comm,Finset.mul_sum] using
      mul_le_mul_of_nonneg_left h hc)

variable {m r : ℕ} (G : Graph n m) (hr : 0 < r)

def lapScans (w : LapTape n m r) :=
  scans w Fin.succ (Nat.le_succ n) (lapStart G r hr)
    (split_size (Schur.grounded G 0 (fun _ => le_rfl)) r hr)

/-- The same allowance as for one unit of work per draw covers one unit
per skipped endpoint. This includes all tapes on which the solver fails. -/
theorem lap_scan_mean {f : LapTape n m r → ℝ} {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (cost : ∀ u, f u ≤ a + b * (lapOutcome G hr u).draws + c * lapScans G hr u) :
    lapTrial B G hr f ≤ a + (b+c) * (2 * (m+n : ℕ) * (r:ℝ) * (1 + Nat.clog 2 n)) := by
  refine (scan_average B (Fin.succ_injective n) _ _ f
    (fun z => a + b * z.draws) hc cost).trans ?_
  have eq (z : Store (n+1)) :
      a + b * z.draws + c * ((z.draws:ℝ) - (lapStart G r hr).draws) = a + (b+c) * z.draws := by
    rw [show (lapStart G r hr).draws = 0 from rfl,Nat.cast_zero]
    ring
  unfold lapStart at eq
  simp_rw [eq]
  rw [affine]
  have bound := (expected_setup (Schur.grounded G 0 (fun _ => le_rfl)) r hr (active n)).1
  rw [active_card] at bound
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left bound (add_nonneg hb hc))

end
end GraphAlgorithms.Elim.Incidence
