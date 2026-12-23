import Algorithms.Matrix.JohnsonLindenstrauss.Automatic

open MatrixAlgorithms.JL SC

-- Two opposite choices for the second sign cancel the mixed term exactly.
#guard estimateRat (fun j i : Fin 2 => j = 0 || i = 0)
  (fun i => if i = 0 then 3 else 4) == 25

-- No ambient coordinates means every projection is zero.
#guard estimateRat (fun _ : Fin 1 => Fin.elim0) (Fin.elim0 : Fin 0 → ℚ) == 0

example {k n : ℕ} (ω : Fin k → Fin n → Bool) (x : Fin n → ℝ) :
    energy (embed ω x - embed ω x) = 0 := by
  simp [energy]

-- There need not be a distinctness proof or a nonempty coordinate set.
example {Q I : Type} [Fintype Q] [Fintype I] [DecidableEq I] (x : Q → I → ℝ) :
    risk (fun ω : Fin (rows (Fintype.card Q ^ 2) (1/3) (1/100)) → I → Bool => ∀ i j,
      |energy (embed ω (x i) - embed ω (x j)) - energy (x i - x j)| ≤
        1/3 * energy (x i - x j)) ≤ 1/100 :=
  pairwise x (by norm_num) (by norm_num) (by norm_num) le_rfl

namespace Tests.GeneratedProjection
open MatrixAlgorithms MatrixAlgorithms.JL RAMLib
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

-- No coordinates and no coin calls. The result is a single zero entry.
example (t : Words.State) (h : Words.Written 2 0 1 (Words.start 2 0 1) t) :
    let c := client 1 (0 : Vec 0)
    ExecutesSlice (M := real) 32 c.program (c.entry t) (vectorEnc.encode [0]) 28 := by
  have bits : width 1 0 ≤ 32 := by decide
  have run := (generated (0 : Vec 0) bits h).2
  have eq (σ : Fin 1 → Fin 0 → Bool) : List.ofFn (project σ (0 : Vec 0)) = [0] := by
    simp [List.ofFn_succ,project]
  simpa only [eq, client, consumerTime] using! run

private theorem enough : rows (2^2) (1/2) (1/10) ≤ 224 := by
  have h : Real.log 80 ≤ 7 := by
    rw [Real.log_le_iff_le_exp (by norm_num), show (7:ℝ) = ↑(7:ℕ)*1 by norm_num,
      Real.exp_natCast_mul]
    exact le_trans (by norm_num : (80:ℝ) ≤ 2^7)
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)
  rw [rows,max_le_iff]
  refine ⟨by decide, Nat.ceil_le.mpr ?_⟩
  norm_num
  linarith

-- Two rows of length two share 448 independent signs. The result
-- occupies two rows of length 224, including for coincident points.
example (A : Dense.Mat 2 2) :
    (Batch.client A 224).Guarantee .word 128 26935 448 (1/10)
      (fun out => ∃ Y : Dense.Mat 2 224,
        out = Dense.tableEnc.encode ⟨2,224,Y⟩ ∧ Batch.Accurate A Y (1/2)) := by
  exact (Batch.project_all A (by norm_num) (by norm_num) (by norm_num) enough
    (by decide : Batch.width 2 2 224 ≤ 128)).2

-- All argument registers, buffer addresses and counters now come from the
-- input. The same 448 fair bits are generated one request at a time.
example (A : Dense.Mat 2 2) :
    Batch.Fixed.Verified Batch.Fixed.list (Batch.front A 224) 128 30979 A 224 (1/2) (1/10) :=
  Batch.Fixed.project_all A (by norm_num) (by norm_num) (by norm_num) enough
    (by decide : Batch.width 2 2 224 ≤ 128)

-- From ε = 1 and δ = 1/2 the field loop stops after 23 updates.
open Dimension in
example (A : Dense.Mat 2 2) :
    Batch.Fixed.Verified Batch.Automatic.list (Batch.Automatic.input A 1 (1/2))
      128 3493 A 24 1 (1/2) := by
  have he : (0:ℝ) < 1 := zero_lt_one
  have hd : (0:ℝ) < 1/2 := by norm_num
  have dim : count (2^2) he le_rfl hd = 24 := by
    have rate_ge : 1 ≤ rate 1 := by norm_num [rate]
    have lo := pass (2^2) he le_rfl hd
    by_contra neq
    rcases lt_or_gt_of_ne neq with h|h
    · have bound := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ rate_ge (Nat.le_of_lt_succ h)) hd.le
      norm_num [rate] at lo bound
      linarith
    unfold count at h
    have early := before (2^2) he le_rfl hd (i := 23) (by omega)
    norm_num [rate] at early
  have h := Batch.Automatic.exact he le_rfl hd A
    (show Batch.width 2 2 (count (2^2) he le_rfl hd) ≤ 128 by rw [dim]; decide)
  rw [dim] at h
  exact h

-- A zero-row table still returns a well-formed header at positive dimension.
open Dimension in
example (A : Dense.Mat 0 3) :
    Batch.Fixed.Verified Batch.Automatic.list (Batch.Automatic.input A 1 (1/2))
      64 164 A 1 1 (1/2) := by
  have h : upper (0^2) 1 (1/2) = 1 := by simp [upper]
  obtain ⟨k,lo,hi,run⟩ := Batch.Automatic.project_all zero_lt_one le_rfl (by norm_num) A
    (show Batch.width 0 3 (upper (0^2) 1 (1/2)) ≤ 64 by rw [h]; decide)
  have eq : k = 1 := (hi.trans_eq h).antisymm ((rows_pos _ _ _).trans_le lo)
  subst k
  exact run

end Tests.GeneratedProjection
