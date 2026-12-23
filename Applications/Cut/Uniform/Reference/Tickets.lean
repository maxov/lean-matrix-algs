import Applications.Cut.Uniform.Reference.Deadline
import Applications.Cut.Uniform.Solver.Stream

/-! Charge the bit source as well as the checked solve. The equality
of expectations permits every continuation, including one that
chooses its next request from the complete ticket supply. -/
noncomputable section
namespace UniformCut.RAM
open GraphAlgorithms.Elim GraphAlgorithms.Elim.Incidence MatrixAlgorithms Work Cslib
variable {n m : ℕ}

def ticketTime (n m : ℕ) :=
  Discrete.sourceTime n m (Adaptive.confidence n onlineExponent 5)

def ticketWidth (n : ℕ) := 2100000 * bits n

def streamDeadline (n m : ℕ) :=
  let k := Adaptive.confidence n onlineExponent 5
  Machine.Stream.fuel n m (logCopies n k) k (Conditioning.solverBits (Work.precision n onlineExponent 5) 13)

theorem stream_width (hn : 2 ≤ n) (density : m ≤ n^2) :
    let k := Adaptive.confidence n onlineExponent 5
    Machine.Stream.Wide n m (logCopies n k) (Conditioning.solverBits (Work.precision n onlineExponent 5) 13)
      k (ticketWidth n) := by
  intro k
  have lo := bits_two hn
  have hi : Conditioning.solverBits (Work.precision n onlineExponent 5) 13 + 1 ≤ 2^(18 + bits n) := by
    have a := Nat.mul_le_mul_left (2^18) (Nat.lt_two_pow_self (n := bits n)).le
    rw [pow_add]
    unfold Conditioning.solverBits Work.precision onlineExponent
    omega
  have bound := Nat.clog_le_of_le_pow hi
  have size : levels (m+n) k ≤ 4000*bits n := levels_bound hn density
  apply Machine.Stream.wide_of_levels
  unfold ticketWidth
  omega

theorem ticket_source (G : GraphAlgorithms.Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i)
    (hn : 2 ≤ n) (density : m ≤ n^2) :
    let k := Adaptive.confidence n onlineExponent 5
    let r := logCopies n k
    let B := Discrete.bits n m r k
    let C := Discrete.count n m r k
    let z := RAMLib.Words.run .bit (ticketWidth n) 0 C B
    z.IsQueryBounded (B*C) ∧ OracleComp.QueriesSatisfy (· = 1) z ∧
    B*C ≤ ticketTime n m ∧
    (∀ cfg ∈ z.support, ∃ t, cfg = .halted 0 t ∧
      RAMLib.Words.Written 0 C B (RAMLib.Words.start 0 C B) t) ∧
    ∀ f, z.expectReal (fun cfg => f (Discrete.tickets G d pos (logCopies_pos n k)
        (k := k) (RAMLib.Words.observe 0 C B cfg))) =
      (Sampler.binary.law G d pos k).mean f := by
  have h := levels_bound hn density
  exact Discrete.source_law G d pos (Adaptive.confidence n onlineExponent 5)
    (by unfold ticketWidth; omega)

theorem ticket_bound (hn : 2 ≤ n) (density : m ≤ n^2) :
    ticketTime n m + streamDeadline n m ≤ (n+m)*(bits n^94 * 9) := by
  have h := bits_two hn
  have size := levels_bound hn density
  have source : ticketTime n m ≤ (n+m)*bits n^94 := by
    apply (Discrete.source_cost n m (Adaptive.confidence n onlineExponent 5)).2.2.trans
    calc
      _ ≤ 5000000 * ((2*(n+m)) * (4000*bits n)^4) := by gcongr; omega
      _ = (n+m)*((5000000*2*4000^4)*bits n^4) := by ring
      _ ≤ (n+m)*(bits n^90*bits n^4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        ((by decide : 5000000*2*4000^4 ≤ 2^90).trans (Nat.pow_le_pow_left h _)))
      _ = _ := by rw [← pow_add]
  have cost : streamDeadline n m ≤ 8 * ((n+m)*bits n^94) :=
    (Machine.Stream.fuel_le ..).trans (Nat.mul_le_mul_left 8 (solveDeadline_small hn density))
  exact (Nat.add_le_add source cost).trans_eq (by ring)

theorem ticket_and_solve (hn : 2 ≤ n) (density : m ≤ n^2) :
    ticketTime n m + streamDeadline n m ≤ (n+m)*bits n^onlineExponent := by
  have h := bits_two hn
  apply (ticket_bound hn density).trans
  calc
    _ ≤ (n+m)*(bits n^94 * bits n^4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      ((by decide : 9 ≤ 2^4).trans (Nat.pow_le_pow_left h _)))
    _ ≤ _ := by
      rw [← pow_add]
      exact Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (bits_pos n) (by decide))

end UniformCut.RAM
