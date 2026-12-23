import Algorithms.Laplacian.Variants.Grid.Checked
import Algorithms.Laplacian.Variants.Shifted.NearLinear

/-! Width and clock bounds for the shifted stream solver. The source
cost is separate so several right-hand sides can share the same bits. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Stream
noncomputable section
variable {n m k p w : ℕ}

theorem fuel_le (n m k p : ℕ) :
    fuel n m (logCopies n k) k p ≤ 8 * workLimit n m k p := by
  let r := logCopies n k
  have cap : Discrete.limit n m r k ≤ drawLimit n m r k := min_le_right _ _
  change fuel n m r k p ≤ 8 * (fixed n m r + (Elim.rate ((m+n)*r)+109)*drawLimit n m r k +
    (Refinement.cost n m (drawLimit n m r k) p + 1) + overhead n m)
  unfold fuel checkedTime solveTime buildTime extra Radix.allowance Laplacian.prepTime
    Radix.fixed fixed
  rw [mul_add n (Pool.Machine.fee n) 100, mul_add n (Pool.Machine.fee n) 60, add_mul (Elim.rate _) 109]
  omega

theorem wide_of_levels
    (hw : 12 * (42 * levels (m+n) k + Nat.clog 2 (p+1) + 2) ≤ w) :
    Wide n m (logCopies n k) p k w := by
  let L := levels (m+n) k
  let r := logCopies n k
  let E := 42*L + Nat.clog 2 (p+1)
  have pos : 1 ≤ L := levels_pos ..
  have v : m+n ≤ 2^L :=
    (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide)
      (by unfold L levels; omega))
  have low : levels n k ≤ L := by
    have := Nat.clog_monotone 2 (show n ≤ m+n by omega)
    unfold L levels
    omega
  have rep : r ≤ 2^(10+L*2) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_left (low.trans Nat.lt_two_pow_self.le) _)
  have powPos := Nat.two_pow_pos L
  have A : n+1 ≤ 2^(L+1) := by rw [pow_succ]; omega
  have V : volume n m r ≤ 2^(42*L) := by
    have p1 := Nat.mul_le_mul A (Nat.mul_le_mul v rep)
    rw [← pow_add,← pow_add] at p1
    have p2 : n+m+1 ≤ 2^(L+1) := by rw [pow_succ]; omega
    have small (x : ℕ) (le : x ≤ 42*L-2) := Nat.pow_le_pow_right (n := 2) (by decide) le
    have a := p1.trans (small _ (by omega))
    have b := p2.trans (small _ (by omega))
    have c := rep.trans (small _ (by omega))
    have eq : 2^(42*L) = 2^(42*L-2)*4 := by
      rw [show 4 = 2^2 by decide,← pow_add,Nat.sub_add_cancel (by omega)]
    unfold volume
    omega
  have S : scale n m r p ≤ 2^E := by
    rw [scale,mul_comm,show E = 42*L + Nat.clog 2 (p+1) from rfl,pow_add]
    exact Nat.mul_le_mul V (Nat.le_pow_clog (by decide) _)
  have B : Discrete.alphabet n m r k ≤ 2^E := Nat.pow_le_pow_right (by decide)
    ((Discrete.source_cost n m k).1.trans (Nat.le_add_right _ _))
  have size : widthSize n m r p k ≤ 2^(E+1) := by
    rw [widthSize,pow_succ]
    omega
  have h := (Nat.log_le_clog _ _).trans (Nat.clog_le_of_le_pow size)
  exact (Nat.mul_le_mul_left 12 (Nat.succ_le_succ h)).trans hw

end
end GraphAlgorithms.Elim.Incidence.Machine.Stream
