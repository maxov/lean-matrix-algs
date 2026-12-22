import GraphAlgorithms.Sampled.Online.Paper
import AlgorithmMath.Graph.Schur.Sparse

/-! Matrix input uses one COO triple per strictly upper nonzero with
the conductance sign convention. Any ordering is accepted. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Online Setup
noncomputable section
variable {n m : ℕ} {G : Graph n m} {δ η ε : ℝ}
open GraphAlgorithms.Schur Matrix
variable {q : ℕ} {A : Mat n}

def cubicWork (A : Mat n) : ℝ := nnz A * (1+(Nat.clog 2 n:ℝ))^3

theorem fixed_le (e : Fin q ≃ ↥(Sparse.upper A)) :
    leading n q 2 (1/2) ≤ 16*cubicWork A := by
  unfold leading cubicWork
  rw [show ((2:ℝ)/(1/2))^2 = 16 by norm_num,← mul_assoc]
  gcongr
  exact Sparse.records e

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

/-- The matrix encoding of a connected multigraph uses the total
conductance in either orientation. It gives the same linear system. -/
theorem sparse12 (G : Graph n m) (b : Vec n) (conn : G.PositiveConnected) (hn : 1 < n)
    (sum : ∑ i, b i = 0) (ep : 0 < ε) (e : Fin q ≃ ↥(Sparse.upper G.lap))
    (kind : Words.Source) :
    let H := Sparse.graph G.lap e
    let B := Graph.pinv conn (by omega)
    let j := solveJob H b kind 2 ε (B *ᵥ b)
    H.lap = G.lap ∧ ResultBound H 2 (1/2) j ∧
    (j.peak q 2 (1/2):ℝ) ≤ 76800000000*loadFactor j.src (precision ε)*cubicWork G.lap := by
  let H := Sparse.graph G.lap e
  have c := Sparse.connected G conn e
  have eq : H.lap = G.lap := Sparse.compressed G e
  obtain ⟨inv,bound⟩ := theorem12 H b kind c hn sum (by norm_num : (1:ℝ) < 2) ep
  have same : Graph.pinv c (by omega) = Graph.pinv conn (by omega) :=
    inv.unique (by rw [eq]; exact Graph.pinv_spec conn _)
  rw [same] at bound
  refine ⟨eq,bound,bound.rates.peak.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (fixed_le e) (by positivity)).trans (le_of_eq (by simp only [H,solveJob]; ring))

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact
