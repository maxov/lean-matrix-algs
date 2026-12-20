import GraphAlgorithms.Banked.RandomElimination
import GraphAlgorithms.Banked.QuantileLaw

/-! Relate the measured clique kernel to the random elimination process.
Only the batch calls are priced here. Star access, graph mutation, vertex
selection and tape generation are separate obligations. -/
namespace RealRAM.Elim
noncomputable section
open Finset GraphAlgorithms.Schur Quantile MatrixAlgorithms.SparseFactor
variable {n m : ℕ} {V : Finset (Fin n)} {s z : Store n}

def request (L : Bag n) (k : Fin n) (u v : Vec (degree L k))
    (hu : ∀ i, u i ∈ Set.Ico 0 1) (hv : ∀ i, v i ∈ Set.Ico 0 1) : RAM.Star n :=
  ⟨⟨_,weights L k,u,v,weights_pos L k,hu,hv⟩,endpoint L k⟩

/-- Every input tape produces a legal successor. The actual RAM output
cells hold all the new copies used by this very step. -/
theorem Valid.ram_step {A E : Mat n} {l : List (Fin n)} (h : Valid A l s E)
    (k : Fin n) (u v : Vec (degree s.edges k))
    (hu : ∀ i, u i ∈ Set.Ico 0 1) (hv : ∀ i, v i ∈ Set.Ico 0 1)
    (mem : Memory) (hs : (RAM.Source n).holds (request s.edges k u v hu hv) mem) :
    let r := RealRAM.run RAM.program emptyEnv mem
    let t := (request s.edges k u v hu hv).input.pairs
    Valid A (k::l) (s.step k t) (E + s.delta k t) ∧
      (∀ i : Fin (degree s.edges k), RAM.Cell r.value i (draw s.edges k (t i))) ∧
      s.batchBudget + r.usage.steps ≤ (s.step k t).batchBudget ∧
      r.usage.peakNat ≤ max n (peak (degree s.edges k)) := by
  obtain ⟨out,tm,pk⟩ := RAM.measured_batch _ mem hs
  exact ⟨h.next k _,out.2,Nat.add_le_add_left tm _,pk⟩

open MeasureTheory in
theorem ram_update_mean (L : Bag n) (k : Fin n) (x : Vec n)
    (init : Input → Memory) (ok : ∀ a, inputs.holds a (init a)) :
    (∑ t, ((volume.prod volume)
        (event (weights L k) (weights_pos L k) init t)).toReal *
        (graph (update L k t)).energy x) = quad (schur (graph L).lap k) x := by
  simp_rw [law _ _ _ ok]
  exact update_mean _ _ _

def rate (M : ℕ) := 87 + 62 * height M

theorem Path.budget (p : Path V s z) (M : ℕ) (le : s.edges.length ≤ M) :
    z.batchBudget + s.draws * rate M ≤ s.batchBudget + 21 * V.card + z.draws * rate M := by
  induction p with
  | stop => simp
  | @step V s z k hk t tail ih =>
    have bound : degree s.edges k ≤ M := (List.length_filter_le _ _).trans le
    have cost : RAM.budget (degree s.edges k) ≤ 21 + degree s.edges k * rate M :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (Nat.clog_monotone 2 bound)) _)) _
    have next : (s.step k t).edges.length ≤ M := by simpa [Store.step,size] using le
    have r := ih next
    simp only [Store.step,card_erase_of_mem hk,Nat.add_mul] at r
    have := card_pos.mpr (show V.Nonempty from ⟨k,hk⟩)
    omega

theorem affine (V : Finset (Fin n)) (s : Store n) (a b : ℝ) (f : Store n → ℝ) :
    run V s (fun y => a + b * f y) = a + b * run V s f := by
  induction V using Finset.strongInductionOn generalizing s with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl|ne
    · rw [run_empty,run_empty]
    have pos : (V.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ne).ne'
    rw [unfold_run ne,unfold_run ne]
    have eq (k : Fin n) (hk : k ∈ V) :
        (∑ t, prob (weights s.edges k) t *
          run (V.erase k) (s.step k t) (fun y => a + b * f y)) =
        a + b * ∑ t, prob (weights s.edges k) t * run (V.erase k) (s.step k t) f := by
      simp_rw [ih _ (erase_ssubset hk),mul_add]
      rw [sum_add_distrib,← sum_mul,prob_sum _ (weights_pos _ _),one_mul,mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [sum_congr rfl eq,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    field_simp

/-- Expected sum of the certified per-batch budgets, including the empty
calls. There is no independence assumption on successive star sizes. -/
theorem expected_batches (G : Graph n m) (r : ℕ) (hr : 0 < r) (V : Finset (Fin n)) :
    run V (initial (split G r hr)) (fun y => (y.batchBudget : ℝ)) ≤
      21 * V.card + (rate (m*r) : ℝ) * (2 * m * r * (1 + Nat.clog 2 V.card)) := by
  let f : Store n → ℝ := fun y => y.draws
  refine (run_mono (g := fun y => 21 * V.card + (rate (m*r) : ℝ) * f y) ?_).trans ?_
  · intro y path
    have h := path.budget (m*r) (split_size G r hr)
    simp only [initial,zero_mul,add_zero,zero_add] at h
    rw [Nat.mul_comm y.draws] at h
    dsimp [f]
    exact_mod_cast h
  rw [affine]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (expected_setup G r hr V).1 (by positivity))

end
end RealRAM.Elim
