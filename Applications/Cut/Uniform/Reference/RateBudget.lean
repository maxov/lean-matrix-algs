import Applications.Cut.Uniform.Reference.FirstRequest
import Applications.Cut.Uniform.Solver.Iterations

/-! Price the complete rate loop, including the live one-bit source,
private checked solver, in-place updates and all request transfers. -/
noncomputable section
namespace UniformCut.RAM
open Work GraphAlgorithms.Elim GraphAlgorithms.Elim.Incidence RAMLib RAMLib.Online
variable {n m w : ℕ} {wide : 2^1 < 2^w}

theorem drawTime_le (wide : 2^1 < 2^w) (n m k : ℕ) :
    Machine.Stream.drawTime (Source.coin w wide) n m (logCopies n k) k ≤
      3 * Discrete.sourceTime n m k :=
  WordTable.time_le wide _ _

namespace Numerical.Board

def rateTime (src : Online.Source) (n m : ℕ) :=
  RateLoop.rounds n * RateLoop.per src n m (tickets n) (precision n)

theorem rateTime_le (wide : 2^1 < 2^w) (hn : 2 ≤ n) (density : m ≤ n^2) :
    rateTime (Source.coin w wide) n m ≤ (n+m)*bits n^105 := by
  have h := bits_two hn
  have pos := bits_pos n
  let M := (n+m)*bits n^94
  have le : n+m ≤ M := Nat.le_mul_of_pos_right _ (pow_pos pos _)
  have root : RateLoop.rootTime n (precision n) ≤ M := by
    apply (RateLoop.rootTime_le (p := Work.precision n onlineExponent 5)
      (by omega : 0 < n) (pos.trans_le (precision_ge ..))).trans
    calc
      _ = n*((4000*2469)*bits n) := by unfold Work.precision onlineExponent; ring
      _ ≤ (n+m)*(bits n^24 * bits n) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _
        ((by decide : 4000*2469 ≤ 2^24).trans (Nat.pow_le_pow_left h _)))
      _ ≤ M := by
        rw [← pow_succ]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by decide))
  have tick : ticketTime n m + streamDeadline n m ≤ M*9 := by
    unfold M
    rw [Nat.mul_assoc]
    exact ticket_bound hn density
  have draw : Machine.Stream.drawTime (Source.coin w wide) n m (copies n) (tickets n) ≤
      3*ticketTime n m := drawTime_le ..
  have cost : RateLoop.per (Source.coin w wide) n m (tickets n) (precision n) ≤ M * 1024 := by
    change 21*m+34*n+77+(Machine.Stream.drawTime (Source.coin w wide) n m (copies n) (tickets n)+
      (10*streamDeadline n m+6)+(7*n+8+RateLoop.rootTime n (precision n))) ≤ _
    omega
  have rounds : RateLoop.rounds n ≤ bits n := by simpa using rate_calls (List.finRange n)
  apply (Nat.mul_le_mul rounds cost).trans
  have c : 1024 ≤ bits n^10 := Nat.pow_le_pow_left h 10
  apply (Nat.mul_le_mul_left (bits n) (Nat.mul_le_mul_left M c)).trans_eq
  unfold M
  rw [mul_left_comm,mul_assoc,← pow_succ',← pow_add]

end Numerical.Board
end UniformCut.RAM
