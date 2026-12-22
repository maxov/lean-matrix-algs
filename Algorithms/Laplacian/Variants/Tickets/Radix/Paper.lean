import Algorithms.Laplacian.Variants.Tickets.Radix.Factor
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Rewrite the implicit sparse factor in permuted matrix notation and
instantiate the copy schedule with a real confidence exponent. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Radix
open MatrixAlgorithms MatrixAlgorithms.SparseFactor GraphAlgorithms.Schur Matrix Finset
open Laplacian (Encodes ldlt Sandwich)
noncomputable section
variable {n m k w : ℕ} {ε δ : ℝ}

def permuted (σ : Equiv.Perm (Fin n)) (L : Mat n) (d : Vec n) :=
  let P := σ.permMatrix ℝ
  P * L * diagonal d * Lᵀ * Pᵀ

/-- The row-operation representation specifies a PLDLᵀPᵀ decomposition.
The identity includes the entries on the diagonal of the triangular factor. -/
theorem permutation {F : Raw n n} {C : Mat n} (h : Encodes F C) :
    ∃ (σ : Equiv.Perm (Fin n)) (L : Mat n) (d : Vec n),
      (∀ i, L i i = 1) ∧ (∀ i j, i < j → L i j = 0) ∧
      (∀ i, 0 ≤ d i) ∧ nnz L = nnz C ∧ permuted σ L d = ldlt F C := by
  obtain ⟨σ,unit,lower⟩ := h.triangular
  let L := C.submatrix σ.symm σ.symm
  let d := fun i => F.pivot (σ.symm i) / 2
  refine ⟨σ,L,d,fun i => unit _,?_,fun i => div_nonneg (h.nonneg _) (by norm_num),?_,?_⟩
  · intro i j lt
    exact lower _ _ (by simpa using lt)
  · apply card_bij (fun a _ => (σ.symm a.1,σ.symm a.2))
    · intro a ha
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
    · intro a _ b _ eq
      exact Prod.ext (σ.symm.injective (congrArg Prod.fst eq)) (σ.symm.injective (congrArg Prod.snd eq))
    intro a ha
    refine ⟨(σ a.1,σ a.2),?_,by simp⟩
    simpa [L] using ha
  let P := σ.permMatrix ℝ
  let D := diagonal (fun i => F.pivot i / 2)
  have left : P * L = C * P := by
    unfold P Equiv.Perm.permMatrix
    rw [PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv]
    ext i j
    simp [L]
  have center : P * diagonal d = D * P := by
    unfold P Equiv.Perm.permMatrix
    rw [PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv]
    ext i j
    simp [D,d,diagonal_apply,Equiv.eq_symm_apply]
  have cancel : P * Pᵀ = 1 := by
    unfold P
    rw [transpose_permMatrix,← permMatrix_mul,inv_mul_cancel,permMatrix_one]
  change P * L * diagonal d * Lᵀ * Pᵀ = C * D * Cᵀ
  rw [Matrix.mul_assoc _ Lᵀ,← transpose_mul,left,Matrix.mul_assoc C,center,transpose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P,cancel,Matrix.one_mul]

theorem coefficient_le (hd : 1 < δ) (he : 0 < ε) (half : ε ≤ 1/2) :
    (coefficient ⌈δ⌉₊ ε:ℝ) ≤ 18433 * (δ/ε)^2 := by
  have hd' : 0 < δ := by linarith
  have a : 1 + (⌈δ⌉₊:ℝ) ≤ 3*δ := by linarith [Nat.ceil_lt_add_one hd'.le]
  have b : (⌈ε⁻¹⌉₊:ℝ) ≤ 2*ε⁻¹ := by
    have : 1 ≤ ε⁻¹ := (one_le_inv₀ he).mpr (by linarith)
    linarith [Nat.ceil_lt_add_one (inv_pos.mpr he).le]
  have u : 1 ≤ (δ/ε)^2 := one_le_pow₀ ((one_le_div he).mpr (by linarith))
  unfold coefficient
  push_cast
  refine le_trans (b := (δ/ε)^2 + 512 * (2*ε⁻¹)^2 * (3*δ)^2) ?_ ?_
  · gcongr
  exact le_of_eq (by ring)

/-- Theorem 3.1 with an integer confidence schedule, for the actual radix
program. The permutation is implicit in the elimination representation.
The bound counts input edge records, including parallel copies. -/
theorem paper_factor (G : Graph n m) (B : Bins) (hd : 1 < δ) (he : 0 < ε)
    (half : ε ≤ 1/2) (hn : 0 < n) (edges : 0 < m)
    (cover : ∀ i, ∃ j, G.src j = i ∨ G.dst j = i)
    (hw : Cslib.WordRAM.logWidth 12 (volume n m (copiesFor n (n^⌈δ⌉₊) ε)) ≤ w) :
    let k := n^⌈δ⌉₊
    let r := copiesFor n k ε
    let T := (δ/ε)^2 * m * (1+(Nat.clog 2 n:ℝ))^3
    ∃ (f : LapTape n m r → Raw n n) (j : LapTape n m r → ℕ)
      (σ : LapTape n m r → Equiv.Perm (Fin n))
      (L : LapTape n m r → Mat n) (d : LapTape n m r → Vec n),
      (∀ t, Built G t w (j t) (f t) ∧
        (∀ i, L t i i = 1) ∧ (∀ i j, i < j → L t i j = 0) ∧ (∀ i, 0 ≤ d t i) ∧
        ∃ C, Encodes (f t) C ∧ permuted (σ t) (L t) (d t) = ldlt (f t) C) ∧
      lapTrial B G (copiesFor_pos n k he) (fun t => failureIndicator
        (Sandwich G ε (permuted (σ t) (L t) (d t)))) ≤ 1 / (n:ℝ)^δ ∧
      lapTrial B G (copiesFor_pos n k he) (fun t => (nnz (L t):ℝ)) ≤ 55299*T ∧
      lapTrial B G (copiesFor_pos n k he) (fun t => (j t:ℝ)) ≤ 29492800*T := by
  let k := n^⌈δ⌉₊
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨f,C,j,out,tail,size,cost⟩ := cubic_cholesky G B he half hk
    (le_refl (n^⌈δ⌉₊)) edges cover hw
  choose σ L d unit lower nonneg same eq using fun t => permutation (out t).2
  let T := (δ/ε)^2 * m * (1+(Nat.clog 2 n:ℝ))^3
  have bound : ((coefficient ⌈δ⌉₊ ε * m * (1+Nat.clog 2 n)^3:ℕ):ℝ) ≤ 18433*T := by
    push_cast
    unfold T
    rw [← mul_assoc,← mul_assoc]
    gcongr
    exact coefficient_le hd he half
  refine ⟨f,j,σ,L,d,fun t => ⟨(out t).1,unit t,lower t,nonneg t,C t,(out t).2,eq t⟩,?_,?_,?_⟩
  · simp_rw [eq]
    refine tail.trans (one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _) ?_)
    unfold k
    rw [Nat.cast_pow,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (Nat.le_ceil δ)
  · simp_rw [same]
    exact size.trans ((mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 3)).trans_eq
      (by ring))
  exact cost.trans ((mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 1600)).trans_eq
    (by ring))

end
end GraphAlgorithms.Elim.Incidence.Machine.Radix
