import Algorithms.Laplacian.Elimination.Theory.SampledPivot

/-! Random pivot elimination. The recursion is the finite expectation of
a statistic on final stores. It branches on a uniform remaining vertex,
then on a fresh independent tape for the current incident list. -/
namespace GraphAlgorithms.Elim
open MatrixAlgorithms (Vec)
noncomputable section
open Finset GraphAlgorithms.Schur MatrixAlgorithms.SparseFactor
variable {n m : ℕ} {V : Finset (Fin n)} {s z : Store n}

inductive Path : Finset (Fin n) → Store n → Store n → Prop
  | stop (s : Store n) : Path ∅ s s
  | step {V : Finset (Fin n)} {s z : Store n} {k : Fin n}
      (hk : k ∈ V) (t : Tape (degree s.edges k))
      (tail : Path (V.erase k) (s.step k t) z) : Path V s z

def expect (f : Store n → ℝ) : ℕ → Finset (Fin n) → Store n → ℝ
  | 0, _, a => f a
  | r+1, U, a =>
    (∑ k ∈ U, ∑ t, prob (weights a.edges k) t *
      expect f r (U.erase k) (a.step k t)) / U.card

def run (V : Finset (Fin n)) (s : Store n) (f : Store n → ℝ) :=
  expect f V.card V s

theorem run_empty (s : Store n) (f : Store n → ℝ) : run ∅ s f = f s := by
  simp [run,expect]

theorem unfold_run (ne : V.Nonempty) (s : Store n) (f : Store n → ℝ) :
    run V s f = (∑ k ∈ V, ∑ t, prob (weights s.edges k) t *
        run (V.erase k) (s.step k t) f) / V.card := by
  unfold run
  conv_lhs => rw [← Nat.sub_add_cancel (card_pos.mpr ne),expect]
  congr 1
  exact sum_congr rfl fun i hi => by rw [card_erase_of_mem hi]

theorem run_const (V : Finset (Fin n)) (s : Store n) (c : ℝ) :
    run V s (fun _ => c) = c := by
  induction V using Finset.strongInductionOn generalizing s with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl|h
    · exact run_empty _ _
    rw [unfold_run h]
    have eq (k) (hk : k ∈ V) :
        (∑ t, prob (weights s.edges k) t *
          run (V.erase k) (s.step k t) (fun _ => c)) = c := by
      simp_rw [ih _ (erase_ssubset hk)]
      rw [← sum_mul,prob_sum _ (weights_pos _ _),one_mul]
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,mul_div_cancel_left₀]
    exact_mod_cast (card_pos.mpr h).ne'

theorem run_mono {f g : Store n → ℝ} (h : ∀ y, Path V s y → f y ≤ g y) :
    run V s f ≤ run V s g := by
  induction V using Finset.strongInductionOn generalizing s with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl|ne
    · rw [run_empty,run_empty]
      exact h s (.stop _)
    rw [unfold_run ne,unfold_run ne]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine sum_le_sum fun k hk => sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left ?_ (prob_nonneg _ (weights_pos _ _) _)
    exact ih _ (erase_ssubset hk) (fun y path => h y (.step hk t path))

theorem Path.finish (p : Path V s z) {A E : Mat n} {l : List (Fin n)} (h : Valid A l s E) :
    ∃ order D, Valid A (order ++ l) z D ∧ ∀ i, i ∈ order ↔ i ∈ V := by
  induction p generalizing E l with
  | stop => exact ⟨[],_,h,by simp⟩
  | @step V s z k hk t tail ih =>
    obtain ⟨o,D,v,mem⟩ := ih (h.next k t)
    refine ⟨o ++ [k],D,by simpa using v,?_⟩
    intro i
    simp only [List.mem_append,List.mem_singleton,mem,mem_erase]
    grind

theorem Path.split_finish (G : Graph n m) (r : ℕ) (hr : 0 < r)
    (p : Path V (initial (split G r hr)) z) :
    ∃ order D, Valid G.lap order z D ∧ ∀ i, i ∈ order ↔ i ∈ V := by
  obtain ⟨o,D,h,mem⟩ := p.finish (start _)
  rw [List.append_nil,split_lap] at h
  exact ⟨o,D,h,mem⟩

theorem Path.diagonal (G : Graph n m) (r : ℕ) (hr : 0 < r)
    (p : Path univ (initial (split G r hr)) z) :
    ∃ E, z.ops.length ≤ z.draws ∧ ∀ x,
      quad (G.lap + E) (MatrixAlgorithms.SparseFactor.run (transposed z.ops) x) = diagEnergy z.diag x := by
  obtain ⟨o,E,h,mem⟩ := p.split_finish G r hr
  have all : Complete o := fun i => (mem i).mpr (mem_univ _)
  have eq : pivots z.state = z.diag := by
    funext i
    simp [pivots,Store.state,Store.mat,system,quiet_row (h.gone i (all i))]
  exact ⟨E,h.edits_le,fun x => by rw [← eq]; exact h.trace.factor_energy all x⟩

/-- Harmonic potential, zero at an empty active set. -/
def harmonic : ℕ → ℝ
  | 0 => 0
  | k+1 => harmonic k + 1 / (k+1 : ℝ)

theorem harmonic_mono : Monotone harmonic := by
  apply monotone_nat_of_le_succ
  intro i
  rw [harmonic]
  exact le_add_of_nonneg_right (by positivity)

theorem harmonic_log (n : ℕ) : harmonic n ≤ 1 + Nat.clog 2 n := by
  have inc (a b : ℕ) (ha : 0 < a) :
      harmonic (a+b) ≤ harmonic a + b / (a:ℝ) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [← Nat.add_assoc,harmonic,Nat.cast_add,Nat.cast_succ]
      have le : 1 / ((a:ℝ) + b + 1) ≤ 1 / a :=
        one_div_le_one_div_of_le (by positivity) (by linarith [(Nat.cast_nonneg (α := ℝ) b)])
      rw [add_div,← add_assoc]
      exact add_le_add ih le
  have bound (k : ℕ) : harmonic (2^k) ≤ 1 + k := by
    induction k with
    | zero => norm_num [harmonic]
    | succ k ih =>
      rw [pow_succ,mul_two]
      have h := inc (2^k) (2^k) (by positivity)
      rw [div_self (by positivity)] at h
      push_cast
      linarith
  exact (harmonic_mono (Nat.le_pow_clog (by decide : 1 < 2) n)).trans (bound _)

/-- Any outcome statistic bounded by the number of draws inherits this
estimate. Counts are incident copies, not the running time of List.filter. -/
theorem expected (f : Store n → ℝ) (h : ∀ y, Path V s y → f y ≤ y.draws) :
    run V s f ≤ s.draws + 2 * (s.edges.length : ℝ) * harmonic V.card := by
  induction V using Finset.strongInductionOn generalizing s with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl|ne
    · simpa [run_empty,harmonic] using h s (.stop _)
    let base := (s.draws : ℝ) + 2 * s.edges.length * harmonic (V.card - 1)
    have bound (k : Fin n) (hk : k ∈ V) :
        (∑ t, prob (weights s.edges k) t * run (V.erase k) (s.step k t) f) ≤
          base + degree s.edges k := by
      calc
        _ ≤ ∑ t, prob (weights s.edges k) t * (base + degree s.edges k) := by
          refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (prob_nonneg _ (weights_pos _ _) _)
          have le := ih _ (erase_ssubset hk) (s := s.step k t)
            (fun y path => h y (.step hk t path))
          simp only [Store.step,Nat.cast_add,size,card_erase_of_mem hk] at le
          unfold base
          rw [add_right_comm]
          exact le
        _ = _ := by rw [← sum_mul,prob_sum _ (weights_pos _ _),one_mul]
    have pos : 0 < (V.card : ℝ) := by exact_mod_cast card_pos.mpr ne
    have hand : (∑ k ∈ V, (degree s.edges k : ℝ)) ≤ 2 * s.edges.length := by
      exact_mod_cast handshake s.edges V
    have recH : harmonic V.card = harmonic (V.card-1) + 1 / V.card := by
      have a := card_pos.mpr ne
      conv_lhs => rw [← Nat.sub_add_cancel a,harmonic]
      have eq : (V.card - 1).succ = V.card := by omega
      rw [← Nat.cast_succ,eq]
    rw [unfold_run ne,div_le_iff₀ pos]
    apply (sum_le_sum bound).trans
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,recH]
    refine (add_le_add (le_refl _) hand).trans ?_
    apply le_of_eq
    unfold base
    field_simp
    ring

theorem expected_setup (G : Graph n m) (r : ℕ) (hr : 0 < r) (V : Finset (Fin n)) :
    let a := initial (split G r hr)
    run V a (fun y => (y.draws : ℝ)) ≤ 2 * m * r * (1 + Nat.clog 2 V.card) ∧
    run V a (fun y => (y.ops.length : ℝ)) ≤ 2 * m * r * (1 + Nat.clog 2 V.card) := by
  intro a
  have le : (a.draws : ℝ) + 2 * a.edges.length * harmonic V.card ≤
      2 * m * r * (1 + Nat.clog 2 V.card) := by
    have h : (a.edges.length : ℝ) ≤ (m:ℝ) * r := by exact_mod_cast split_size G r hr
    have nn : 0 ≤ harmonic V.card := harmonic_mono (Nat.zero_le _)
    change (↑(0:ℕ) : ℝ) + _ ≤ _
    rw [Nat.cast_zero,zero_add,mul_assoc (2:ℝ) (m:ℝ)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num)) (harmonic_log _)
      nn (by positivity)
  refine ⟨(expected _ (fun _ _ => le_rfl)).trans le,(expected _ ?_).trans le⟩
  intro y path
  obtain ⟨_,_,h,_⟩ := path.split_finish G r hr
  exact_mod_cast h.edits_le

end
end GraphAlgorithms.Elim
