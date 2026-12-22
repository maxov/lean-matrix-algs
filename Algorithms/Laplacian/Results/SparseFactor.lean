import Algorithms.Laplacian.Results.Factorization
import Algorithms.Laplacian.Results.SparseMatrix

/-! Uniform factorization on symmetric COO input. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Online Setup
noncomputable section
variable {n m : ℕ} {G : Graph n m} {δ η ε : ℝ}
open GraphAlgorithms.Schur Matrix
variable {q : ℕ} {A : Mat n}

theorem fixed_size {q : ℕ} (hn : 1 < n) (hm : n ≤ 2*q) :
    (↑(n+drawLimit n q (Setup.copies n 2 (1/2)) (confidence n 2)):ℝ) ≤
      6500000 * leading n q 2 (1/2) := by
  let M := (q+n)*Setup.copies n 2 (1/2)
  let H := 1+Nat.clog 2 n
  let L := levels n (confidence n 2)
  have he : (0:ℝ) < 1/2 := by norm_num
  have b : (↑(M*H):ℝ) ≤ 50000*leading n q 2 (1/2) :=
    leading_bound hm (by norm_num) he le_rfl
  have l : L ≤ 8*H := by
    have e : (L:ℝ) ≤ 8*H := by
      have le := levels_le n (by norm_num : (1:ℝ) < 2)
      norm_num [H,L] at le ⊢
      exact le
    exact_mod_cast e
  have size : q+n ≤ M := Nat.le_mul_of_pos_right _ (Setup.pos n 2 he)
  have cap : M+1 ≤ 2*M := by omega
  have v : n ≤ M*H := (show n ≤ M by omega).trans (Nat.le_mul_of_pos_right _ (by unfold H; omega))
  have e := Nat.mul_le_mul (Nat.mul_le_mul_left 8 cap) l
  have small : n+8*(M+1)*L ≤ 130*(M*H) := by nlinarith
  refine (Nat.cast_le.mpr small).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left b (by norm_num)).trans (le_of_eq (by ring))

/-- Theorem 1.1 directly for sparse Laplacian matrices with no empty
rows. The identity with A and the bounds use the same input order. -/
theorem sparse11 (A : Mat n) (h : Network A) (rows : ∀ i, shift A i = 0)
    (nonzero : ∀ i, ∃ j, A i j ≠ 0) (hn : 1 < n)
    (e : Fin q ≃ ↥(Sparse.upper A)) (kind : Words.Source) :
    let H := Sparse.graph A e
    let j := factorJob H kind 2 (1/2)
    H.lap = A ∧ Factorization H kind 2 (1/2) ∧
    (j.peak q 2 (1/2):ℝ) ≤ 76800000000*loadFactor j.src 0*cubicWork A ∧
    (↑(n+drawLimit n q (Setup.copies n 2 (1/2)) (confidence n 2)):ℝ) ≤ 104000000*cubicWork A := by
  let H := Sparse.graph A e
  let j := factorJob H kind 2 (1/2)
  have hm := Radix.vertices_le H (Sparse.covers h rows nonzero e)
  have fac : Factorization H kind 2 (1/2) :=
    factorization H kind hn hm (by norm_num) (by norm_num) le_rfl
  refine ⟨Sparse.matrix h rows e,fac,fac.result.rates.peak.trans ?_,(fixed_size hn hm).trans ?_⟩
  · exact (mul_le_mul_of_nonneg_left (fixed_le e) (by positivity)).trans (le_of_eq (by simp only [H,factorJob]; ring))
  exact (mul_le_mul_of_nonneg_left (fixed_le e) (by norm_num)).trans (le_of_eq (by ring))

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact
