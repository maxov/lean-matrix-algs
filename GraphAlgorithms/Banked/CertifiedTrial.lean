import GraphAlgorithms.Banked.IncidenceMeasured
import GraphAlgorithms.EliminationVariance

/-! Probability bounds for the stored projected factor. The same event
works for all right-hand sides, precisions and initial scratch data. -/
namespace GraphAlgorithms.Elim
open RealRAM
noncomputable section
open Finset GraphAlgorithms.Schur MatrixAlgorithms.SparseFactor
variable {n m r k : ℕ}

theorem run_add (V : Finset (Fin n)) (s : Store n) (f g : Store n → ℝ) :
    Elim.run V s (fun z => f z + g z) = Elim.run V s f + Elim.run V s g := by
  induction V using Finset.strongInductionOn generalizing s with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl|ne
    · rw [run_empty,run_empty,run_empty]
    rw [unfold_run ne,unfold_run ne,unfold_run ne,← add_div,← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    simp only [ih _ (erase_ssubset hi),mul_add,sum_add_distrib]

theorem run_scale (V : Finset (Fin n)) (s : Store n) (c : ℝ) (f : Store n → ℝ) :
    Elim.run V s (fun z => c * f z) = c * Elim.run V s f := by
  simpa only [zero_add] using affine V s 0 c f

/-- k is an inverse failure tolerance. Using n+1 handles the empty input. -/
def replication (n k : ℕ) := 8 * (n+1) * (1 + Nat.clog 2 n) * k

theorem replication_pos (n : ℕ) (hk : 0 < k) : 0 < replication n k := by
  unfold replication
  positivity

theorem risk_le (n : ℕ) (hk : 0 < k) : risk n (replication n k) ≤ 1 / (k:ℝ) := by
  rw [risk,div_le_div_iff₀ (by exact_mod_cast replication_pos n hk) (by positivity),one_mul]
  unfold replication
  push_cast
  gcongr
  · exact harmonic_mono (Nat.zero_le _)
  · linarith
  · exact harmonic_log n

namespace Incidence
variable (B : Bins) (G : Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i) (hr : 0 < r)

theorem average_mono {M q : ℕ} {v : Fin q → Fin (n+1)} {a : Store (n+1)}
    (hq : q ≤ n+1) (le : a.edges.length ≤ M) {f g : Supply (n+1) M → ℝ}
    (h : ∀ w, f w ≤ g w) :
    average B v hq a le f ≤ average B v hq a le g := by
  induction q generalizing a f g with
  | zero => exact h blank
  | succ q ih =>
    rw [average,average]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine sum_le_sum fun i _ => sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_
      (prob_nonneg _ (weights_pos _ _) _)
    exact ih _ _ fun _ => h _

theorem failure_mono {P Q : Supply (n+1) ((m+n)*r) → Prop} (h : ∀ w, P w → Q w) :
    trial B G d pos hr (fun w => failureIndicator (Q w)) ≤
      trial B G d pos hr (fun w => failureIndicator (P w)) := by
  apply average_mono
  intro w
  by_cases hw : P w
  · simp [hw,h w hw,failureIndicator]
  simp only [failureIndicator,hw,ite_false]
  split <;> norm_num

theorem spectral_trial :
    trial B G d pos hr (fun w => failureIndicator (Accurate (system G d) (outcome G d pos hr w))) ≤
      risk n r := by
  rw [trial_law B G d pos hr (fun z => failureIndicator (Accurate (system G d) z))]
  exact spectral_failure G d pos hr

def Built (G : Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i) (hr : 0 < r)
    (w : Supply (n+1) ((m+n)*r)) : Prop :=
  let z := outcome G d pos hr w
  ∀ (b : Vec n) (p : ℕ), Hoare builder (Source G d b p r w)
    (fun t => Input G d b t ∧ t.nat 0 2 = p ∧
      ∃ F, Stored F t ∧ Good F (system G d) ∧ F.ops.length ≤ z.draws) (budget n m r z)

theorem built_of_accurate (w : Supply (n+1) ((m+n)*r))
    (accurate : Accurate (system G d) (outcome G d pos hr w)) :
    Built G d pos hr w := by
  have path := outcome_path G d pos hr w
  obtain ⟨E,_,eq,good⟩ := path.factor G d pos
  obtain ⟨F,ops,piv,g⟩ := good ((accurate_iff eq).mp accurate)
  intro b p s src
  obtain ⟨_,inp,prec,out,tm⟩ := builder_spec pos hr src
  exact ⟨⟨inp,prec,out.good ops piv g⟩,tm⟩

theorem builder_failure :
    trial B G d pos hr (fun w => failureIndicator (Built G d pos hr w)) ≤ risk n r := by
  refine (average_le B (Fin.succ_injective n) _ _ _ (fun z => failureIndicator (Accurate (system G d) z))
    ?_).trans (spectral_failure G d pos hr)
  intro w
  change failureIndicator _ ≤ failureIndicator (Accurate (system G d) (outcome G d pos hr w))
  unfold failureIndicator
  split_ifs with b h h
  · exact le_rfl
  · exact zero_le_one
  · exact (b (built_of_accurate G d pos hr w h)).elim
  exact le_rfl

end Incidence
end
end GraphAlgorithms.Elim
