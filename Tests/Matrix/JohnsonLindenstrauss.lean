import Algorithms.Matrix.JohnsonLindenstrauss.Execution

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
