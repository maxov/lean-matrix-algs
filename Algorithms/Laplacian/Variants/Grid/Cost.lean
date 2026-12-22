import Algorithms.Laplacian.Variants.Grid.Bits
import Algorithms.Laplacian.Variants.Grid.Solve

/-! The entropy cost multiplies only the source term. Each refinement
pass uses the factor already in memory. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Stream
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

open Discrete (count bits limit)
variable {n m k a b : ℕ}

/-- The cubic-logarithmic scale for k ≤ n^a. -/
def cubic (n m a : ℕ) := 20000000 * (1+a)^3 * m * (1+Nat.clog 2 n)^3

def rate (src : Words.Source) (n a b : ℕ) :=
  match src with
  | .word => 1
  | .bit => Discrete.bitFactor a b * (1+Nat.clog 2 n)

def Size (src : Words.Source) (n m b : ℕ) := src = .bit → m ≤ n^b

theorem rate_bound (src : Words.Source) (poly : k ≤ n^a) (size : Size src n m b) :
    1 ≤ rate src n a b ∧ Words.calls src (bits n m (logCopies n k) k) ≤ rate src n a b ∧
      Words.per src (bits n m (logCopies n k) k) + 5 ≤ 15*rate src n a b := by
  cases src with
  | word => exact ⟨le_rfl,le_rfl,by change 6 ≤ 15; decide⟩
  | bit =>
    have h := Discrete.bits_polynomial poly (size rfl)
    have pos : 1 ≤ bits n m (logCopies n k) k := Nat.le_add_right _ _
    simp only [rate,Words.calls,Words.per]
    omega

theorem budget_bounds (poly : k ≤ n^a) (edges : 0 < m) (vertices : n ≤ 2*m) (p : ℕ) :
    let r := logCopies n k
    let u := cubic n m a
    count n m r k ≤ u ∧ 1 ≤ u ∧ buildTime n m r k ≤ 21*u ∧ solveTime n m r k p ≤ 21*u+u*p := by
  let r := logCopies n k
  let u := cubic n m a
  have base : Radix.bound n m k 0 ≤ u := by
    simpa only [cubic,u,add_zero,mul_one] using
      (Radix.bound_cubic n m k 0).trans (Radix.cubic_le poly m 0 edges vertices)
  have total : Radix.bound n m k p ≤ u*(1+p) :=
    (Radix.bound_cubic n m k p).trans (Radix.cubic_le poly m p edges vertices)
  rw [mul_add,mul_one] at total
  have fixed : 4*n+16 ≤ Radix.allowance n m r := by unfold Radix.allowance Laplacian.prepTime; omega
  have cap : limit n m r k ≤ drawLimit n m r k := min_le_right _ _
  change count n m r k ≤ u ∧ 1 ≤ u ∧ buildTime n m r k ≤ 21*u ∧ solveTime n m r k p ≤ 21*u+u*p
  change Radix.charge n m r 0 (drawLimit n m r k) (3*drawLimit n m r k) ≤ u at base
  change Radix.charge n m r p (drawLimit n m r k) (3*drawLimit n m r k) ≤ u+u*p at total
  unfold Radix.charge at base total
  unfold count solveTime buildTime extra
  omega

theorem costs (src : Words.Source) (poly : k ≤ n^a) (size : Size src n m b)
    (edges : 0 < m) (vertices : n ≤ 2*m) (p : ℕ) :
    let r := logCopies n k
    let u := cubic n m a
    let q := rate src n a b * u
    requests src n m r k ≤ q ∧
    generation src n m r k + buildTime n m r k ≤ 40*q ∧
    generation src n m r k + solveTime n m r k p ≤ 40*q + u*p := by
  obtain ⟨pos,calls,per⟩ := rate_bound src poly size
  obtain ⟨len,one,build,solve⟩ := budget_bounds poly edges vertices p
  have paid := Nat.mul_le_mul per len
  rw [mul_assoc] at paid
  have ge := Nat.le_mul_of_pos_left (cubic n m a) pos
  refine ⟨Nat.mul_le_mul calls len,?_⟩
  dsimp only [generation,Words.time]
  omega

end
end GraphAlgorithms.Elim.Incidence.Machine.Stream
