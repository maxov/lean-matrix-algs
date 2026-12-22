import Algorithms.Graph.Congestion.Theory.Estimate

/-! Instantiation for capacities in [1,W]. A polynomial edge count
turns the input parameter into O(log(nW)). A second parameter works
for any number of parallel edges. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] {G : Network V E} {W : ℕ}

def sizeBits (n W : ℕ) := 2 + 3*((n*W).log2 + 1)
def multiBits (n m W : ℕ) := (4*n^3 + 2*m*W).log2 + 1

omit [DecidableEq V] [Fintype V] in
private theorem total_le (cap : ∀ e, G.cap e ≤ W) :
    (∑ e, G.cap e) ≤ (Fintype.card E : ℝ) * W := by
  simpa [nsmul_eq_mul] using sum_le_sum (s := univ) (fun e _ => cap e)

omit [DecidableEq V] in
theorem input_general (unit : ∀ e, 1 ≤ G.cap e) (cap : ∀ e, G.cap e ≤ W) :
    G.Input (multiBits (Fintype.card V) (Fintype.card E) W) := by
  let b := multiBits (Fintype.card V) (Fintype.card E) W
  have h : 4*(Fintype.card V:ℝ)^3 + 2*Fintype.card E*W < 2^b := by
    exact_mod_cast (Nat.lt_log2_self : 4*(Fintype.card V)^3 + 2*Fintype.card E*W < 2^b)
  exact ⟨Nat.succ_pos _,unit,by change _ ≤ (2:ℝ)^b; linarith [show (0:ℝ) ≤ 2*Fintype.card E*W by positivity],
    by change _ < (2:ℝ)^b; linarith [total_le cap,show 0 ≤ (Fintype.card V:ℝ)^3 by positivity]⟩

omit [DecidableEq V] in
theorem input_bounded (unit : ∀ e, 1 ≤ G.cap e) (cap : ∀ e, G.cap e ≤ W)
    (hw : 1 ≤ W) (edges : Fintype.card E ≤ (Fintype.card V)^2) :
    G.Input (sizeBits (Fintype.card V) W) := by
  let n := Fintype.card V
  let w := (n*W).log2+1
  have width : n*W < 2^w := Nat.lt_log2_self
  have nv : n ≤ 2^w := (Nat.le_mul_of_pos_right _ hw).trans width.le
  have cut : 2 * Fintype.card E * W < 2^sizeBits n W := by
    calc
      _ ≤ 2*n^2*W := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ edges)
      _ = 2*n*(n*W) := by ring
      _ ≤ 2*2^w*2^w := Nat.mul_le_mul (Nat.mul_le_mul_left _ nv) width.le
      _ = 2^(1+w+w) := by conv_rhs => rw [pow_add,pow_add,pow_one]
      _ < _ := Nat.pow_lt_pow_right (by decide) (by change 1+w+w < 2+3*w; omega)
  refine ⟨by unfold sizeBits; omega,unit,?_,?_⟩
  · suffices 4*n^3 ≤ 2^sizeBits n W by exact_mod_cast this
    apply (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left nv 3)).trans
    change 2^2*(2^w)^3 ≤ 2^(2+3*w)
    rw [pow_add _ 2 (3*w),mul_comm 3,pow_mul]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (total_le cap) (by norm_num : (0:ℝ) ≤ 2))
  rw [← mul_assoc]
  exact_mod_cast cut

end GraphAlgorithms.Congestion.Network
