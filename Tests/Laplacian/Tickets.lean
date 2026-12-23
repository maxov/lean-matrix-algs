import Algorithms.Laplacian.Sampling.Quantile.Random
import Mathlib.Tactic.FinCases

/-! Leading and internal plateaus in a batch with fewer draws than edges. -/
noncomputable section
namespace GraphAlgorithms.Quantile.Checks
open RAMLib RAMLib.Random MatrixAlgorithms
private def values : Vec 4 := ![0,1,0,1]

private theorem nn (i : Fin 4) : 0 ≤ values i := by fin_cases i <;> norm_num [values]

private theorem pos : 0 < ∑ i, values i := by norm_num [values,Fin.sum_univ_four]

example : ticket (by decide) values (0 : Fin 4) = 1 ∧
    ticket (by decide) values (2 : Fin 4) = 3 := by
  have result (j : Fin 4) (i : Fin 4) (h : InBin values (point j) i) :
      i = if j < 2 then 1 else 3 := by
    fin_cases j <;> fin_cases i <;> norm_num [InBin,cum,values,point,Fin.sum_univ_four] at h <;> decide
  exact ⟨result 0 _ (ticket_bin _ nn pos _),result 2 _ (ticket_bin _ nn pos _)⟩

example {w : ℕ} (hw : Machine.width 4 3 2 ≤ w) :
    (Machine.client 3 2 values).Guarantee .bit w 237 6 0
      (fun out => ∃ y : Fin 3 → Fin 4, out = indexEnc.encode (indices y) ∧
        (∀ i, 0 < values (y i)) ∧ True) := by
  have law : mean (fun _ : Words.Buffer 3 2 => miss True) ≤ 0 := by
    simp only [miss,ite_true,mean_const,le_refl]
  have two : Nat.clog 2 4 = 2 := by decide
  simpa only [two] using (Machine.sample_bits (by decide) nn pos hw (fun _ => True) law).2

end GraphAlgorithms.Quantile.Checks
