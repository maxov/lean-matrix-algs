import Algorithms.Laplacian.Elimination.Theory.Parameters
import Algorithms.Laplacian.Schur.Theory.Triangular
import Algorithms.Laplacian.Variants.Tickets.Laplacian.Factor

/-! The ordinary matrix interpretation of the sparse RAM answer.
L is unit lower triangular in pivot order. The stored diagonal is
twice D so the same output also implements a damped solve. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Laplacian
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.SparseFactor
open GraphAlgorithms.Schur Matrix
noncomputable section
variable {n m r k w : ℕ} (G : Graph n m) {ε : ℝ}

structure Encodes (F : Raw n n) (L : Mat n) : Prop where
  triangular : ∃ σ, UnitLower L σ
  nonneg : ∀ i, 0 ≤ F.pivot i
  inverse : ∀ x, MatrixAlgorithms.SparseFactor.run (transposed F.ops) (Lᵀ *ᵥ x) = x

def ldlt (F : Raw n n) (L : Mat n) := L * diagonal (fun i => F.pivot i / 2) * Lᵀ

def Sandwich (ε : ℝ) (H : Mat n) : Prop :=
  ∀ x, (1-ε)*G.energy x ≤ quad H x ∧ quad H x ≤ (1+ε)*G.energy x

theorem matrix_bound {F : Raw n n} {L : Mat n} (enc : Encodes F L)
    (ok : Approximates G ε F) : Sandwich G ε (ldlt F L) := by
  intro x
  have eq : quad (ldlt F L) x = diagEnergy F.pivot (Lᵀ *ᵥ x) / 2 := by
    rw [quad,ldlt,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]
    unfold diagEnergy dotProduct
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal]
    ring
  have h := ok (Lᵀ *ᵥ x)
  dsimp only at h
  rw [enc.inverse] at h
  rwa [eq]

theorem encoded {z : Store (n+1)} {F : Raw n n} (hr : 0 < r)
    (path : Path (active n) (lapStart G r hr) z) (rep : Represents z F) :
    ∃ L, Encodes F L ∧ nnz L ≤ n + z.draws := by
  obtain ⟨o,E,v,mem⟩ := path.split_finish (grounded G 0 (fun _ => le_rfl)) r hr
  obtain ⟨order,eq,done⟩ := order_of_active o mem
  obtain ⟨tri,inv⟩ := (project_trace v.trace eq).triangular done
  refine ⟨lower (z.ops.filterMap project),⟨tri,?_,?_⟩,
    (lower_nnz _).trans (Nat.add_le_add_left
      ((List.length_filterMap_le _ _).trans v.edits_le) _)⟩
  · intro i
    rw [rep.pivot]
    exact mul_nonneg (by norm_num) (v.nonneg _)
  intro x
  rw [transpose_action rep.action]
  exact inv x

/-- Expected sparsity counts the diagonal of L as well as its off-diagonal
support. The probability, size and execution statements use the same output. -/
theorem cholesky_trial (hr : 0 < r) (B : Bins) (he : 0 < ε) (half : ε ≤ 1/2) (hk : 0 < k)
    (copies : 16 * (4 * (levels n k : ℝ) / ε)^2 ≤ r)
    (hw : Cslib.WordRAM.logWidth 12 (volume n m r) ≤ w) :
    ∃ (f : LapTape n m r → Raw n n) (L : LapTape n m r → Mat n) (j : LapTape n m r → ℕ),
      (∀ t, Built G t w (j t) (f t) ∧ Encodes (f t) (L t)) ∧
      lapTrial B G hr (fun t => failureIndicator (Sandwich G ε (ldlt (f t) (L t)))) ≤ 1 / (k:ℝ) ∧
      lapTrial B G hr (fun t => (nnz (L t) : ℝ)) ≤ n + (meanDraws n m r : ℝ) ∧
      lapTrial B G hr (fun t => ((f t).ops.length : ℝ)) ≤ meanDraws n m r ∧
      lapTrial B G hr (fun t => (j t : ℝ)) ≤ setupLimit n m r (meanDraws n m r) := by
  obtain ⟨f,j,run,rep,_,size,cost⟩ := represented_trial G hr B he half hk copies hw
  choose L enc le using fun t => encoded G hr (lap_path G hr t) (rep t)
  refine ⟨f,L,j,fun t => ⟨run t,enc t⟩,lap_factor_failure B G hr he half hk copies _
    (fun t good => matrix_bound G (enc t) (factor_approx G (rep t) good)),?_,size,cost⟩
  refine (lap_mean B G hr (a := n) (b := 1) zero_le_one ?_).trans_eq ?_
  · intro t
    rw [one_mul]
    exact_mod_cast le t
  unfold meanDraws
  push_cast
  ring

/-- The expected nonzero bound has three logarithms at polynomial
confidence. The input size is m+n, including isolated vertices. -/
theorem cubic_size {a : ℕ} (hk : k ≤ n^a) (m : ℕ) (ε : ℝ) :
    n + meanDraws n m (copiesFor n k ε) ≤
      (1 + 512 * ⌈ε⁻¹⌉₊^2 * (1+a)^2) * (m+n) * (1 + Nat.clog 2 n)^3 := by
  let h := 1 + Nat.clog 2 n
  have one : 0 < h^3 := by unfold h; positivity
  have hn : n ≤ (m+n)*h^3 := (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ one)
  unfold meanDraws copiesFor
  have hl := Nat.pow_le_pow_left (levels_polynomial hk) 2
  refine (Nat.add_le_add hn (Nat.mul_le_mul_right h (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ hl)))).trans_eq ?_
  unfold h
  ring

end
end GraphAlgorithms.Elim.Incidence.Machine.Laplacian
