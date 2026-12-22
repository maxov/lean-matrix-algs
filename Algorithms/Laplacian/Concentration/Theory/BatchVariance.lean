import Algorithms.Laplacian.Sampling.Clique.Theory.Batch

/-! Second moments of additive statistics of the actual pair tapes.
All expectations here are finite sums, including a single empty tape
when the pivot has no incident edges. -/
namespace GraphAlgorithms.Elim.Moment
open MatrixAlgorithms (Vec)
noncomputable section
open Finset
variable {d : ℕ} {w : Vec d}

def avg (w : Vec d) (f : Tape d → ℝ) := ∑ t, prob w t * f t

theorem mono (hw : ∀ i, 0 < w i) {f g : Tape d → ℝ} (h : ∀ t, f t ≤ g t) :
    avg w f ≤ avg w g :=
  sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h t) (prob_nonneg _ hw _)

theorem const (hw : ∀ i, 0 < w i) (b : ℝ) : avg w (fun _ => b) = b := by
  rw [avg,← sum_mul,prob_sum w hw,one_mul]

theorem add (w : Vec d) (f g : Tape d → ℝ) :
    avg w (fun t => f t + g t) = avg w f + avg w g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem sub (w : Vec d) (f g : Tape d → ℝ) :
    avg w (fun t => f t - g t) = avg w f - avg w g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem scale (w : Vec d) (c : ℝ) (f : Tape d → ℝ) :
    avg w (fun t => c * f t) = c * avg w f := by
  rw [avg,avg,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem sums {ι : Type} [Fintype ι] (w : Vec d) (f : Tape d → ι → ℝ) :
    avg w (fun t => ∑ i, f t i) = ∑ i, avg w (fun t => f t i) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

def mean (w : Vec d) (f : Pair d → ℝ) :=
  ∑ p : Pair d, GraphAlgorithms.CliqueSample.mass w p.1 p.2 * f p

theorem single (hw : ∀ i, 0 < w i) (f : Pair d → ℝ) (i : Fin d) :
    avg w (fun t => f (t i)) = mean w f := by
  rw [avg,one_draw _ hw,mean,Fintype.sum_prod_type]

theorem cross (w : Vec d) (f : Pair d → ℝ) (zero : mean w f = 0)
    {i j : Fin d} (ne : i ≠ j) :
    avg w (fun t => f (t i) * f (t j)) = 0 := by
  let g (l : Fin d) (p : Pair d) :=
    GraphAlgorithms.CliqueSample.mass w p.1 p.2 * ((if l = i then f p else 1) * (if l = j then f p else 1))
  have eq (t : Tape d) : prob w t * (f (t i) * f (t j)) = ∏ l, g l (t l) := by
    simp only [g,prob,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true]
  simp only [avg,eq]
  rw [← Fintype.prod_sum g]
  apply prod_eq_zero (mem_univ i)
  simpa [g,ne,mean] using zero

theorem centered_square (hw : ∀ i, 0 < w i) (f : Pair d → ℝ) :
    avg w (fun t => (∑ i, (f (t i) - mean w f))^2) ≤
      avg w (fun t => ∑ i, (f (t i))^2) := by
  let g := fun p => f p - mean w f
  have expand (t : Tape d) : (∑ i, g (t i))^2 = ∑ i, ∑ j, g (t i) * g (t j) := by
    simp only [sq,sum_mul_sum]
  change avg w (fun t => (∑ i, g (t i))^2) ≤ _
  simp only [expand,sums]
  apply sum_le_sum
  intro i _
  have zero : mean w g = 0 := by
    rw [← single hw g i]
    simp only [g,sub,single hw f,const hw,sub_self]
  rw [sum_eq_single i]
  · have eq (t : Tape d) :
        g (t i) * g (t i) = (f (t i))^2 - 2*mean w f * f (t i) + (mean w f)^2 := by
      unfold g; ring
    simp_rw [eq]
    rw [add,sub,scale,single hw f,const hw]
    nlinarith only [sq_nonneg (mean w f)]
  · intro j _ ne
    exact cross _ _ zero (Ne.symm ne)
  simp

theorem variance (hw : ∀ i, 0 < w i) (f : Pair d → ℝ) (b c : ℝ)
    (y : Tape d → ℝ) (shape : ∀ t, y t = b + ∑ i, f (t i)) (unbiased : avg w y = c) :
    avg w (fun t => (y t)^2) ≤ c^2 + avg w (fun t => ∑ i, (f (t i))^2) := by
  have center (t : Tape d) :
      y t - c = ∑ i, (f (t i) - mean w f) := by
    rw [← unbiased,funext shape]
    simp only [add,const hw,sums,single hw f,sum_sub_distrib,add_sub_add_left_eq_sub]
  have sq (t : Tape d) : (y t)^2 = (y t - c)^2 + 2*c*y t - c^2 := by ring
  simp_rw [sq,center]
  rw [sub,add,scale,unbiased,const hw]
  linarith only [centered_square hw f]

end
end GraphAlgorithms.Elim.Moment
