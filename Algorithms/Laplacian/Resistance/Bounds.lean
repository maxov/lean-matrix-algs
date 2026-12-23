import Algorithms.Laplacian.Resistance.Online
import Algorithms.Laplacian.Variants.Grid.CheckedCost

/-! Shared word and instruction bounds for resistance queries and the
spectral sparsifier. All confidence and accuracy parameters are explicit.
The dynamic range of the weights enters only through square-root precision. -/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance
open MatrixAlgorithms Elim Elim.Accelerated Elim.Incidence Elim.Incidence.Machine
open RAMLib RAMLib.Online
variable {n m r K Y h v : ℕ} {W ε : ℝ}

def factorWidth (n m K : ℕ) := 12*(42*levels (m+n) K+2)

def width (n m r K Y h : ℕ) (W ε : ℝ) :=
  max (factorWidth n m K)
    (Cslib.WordRAM.logWidth 8 (n+m+r+bits m Y+h+prepareBits W ε+2)) + 1

theorem allocation (gap : batchEnd n m r ≤ h) (hw : width n m r K Y h W ε ≤ v) :
    Allocation n m r K Y h (factorWidth n m K) v ∧
      prepareBits W ε + 1 < 2^v ∧ batchEnd n m r+1+m < 2^v ∧ 2^1 < 2^v := by
  let u := v-1
  have high : factorWidth n m K ≤ u := by unfold u width at *; omega
  have low : Cslib.WordRAM.logWidth 8 (n+m+r+bits m Y+h+prepareBits W ε+2) ≤ u := by
    unfold u width at *
    omega
  have hw' : factorRoom n m K (factorWidth n m K) :=
    Stream.wide_of_levels (by simp [factorWidth])
  have cap := (space_of_width low).2
  have bound : 2^factorWidth n m K ≤ (2:ℕ)^u := Nat.pow_le_pow_right (by decide) high
  have half : 2^v = 2^u*2 := by
    rw [← pow_succ,show u+1 = v by unfold u; unfold width at hw; omega]
  have unit : 2^1 < 2^v := by rw [half]; omega
  rw [half] at unit
  exact ⟨⟨hw',gap,by rw [half]; omega,by rw [half]; omega,by rw [half]; omega⟩,
    by rw [half]; omega,by rw [half]; omega,by rw [half]; exact unit⟩

def cubic (n m K : ℕ) := (m+n+1)*levels (m+n) K^3

def near (n m r K Y : ℕ) (W ε : ℝ) :=
  cubic n m K * (levels (m+n) K + r*(bits m Y+1)) + m*prepareBits W ε

theorem cubic_ge (n m K : ℕ) : m+n+1 ≤ cubic n m K :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (levels_pos ..))

private theorem charges (n m K : ℕ) :
    Radix.allowance n m (logCopies n K) + 295*limit n m K ≤ 5000000*cubic n m K := by
  let d := limit n m K
  let c := logCopies n K
  have bound := Radix.bound_cubic n m K 0
  change Radix.charge n m c 0 d (3*d) ≤ Radix.cubic n m K 0 at bound
  have low : levels n K ≤ levels (m+n) K := by
    have := Nat.clog_monotone 2 (show n ≤ m+n by omega)
    unfold levels
    omega
  have cap : Radix.cubic n m K 0 ≤ 5000000*cubic n m K := by
    unfold Radix.cubic cubic
    rw [add_zero,mul_one,Nat.mul_assoc 5000000]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low _))
  have := bound.trans cap
  unfold Radix.charge at this
  change Radix.allowance n m c + 295*d ≤ _
  omega

theorem limit_bound (n m K : ℕ) : limit n m K ≤ 17000*cubic n m K := by
  have := charges n m K
  omega

theorem installCost_le (n m K : ℕ) : installCost n m K ≤ 60000000*cubic n m K := by
  have base := charges n m K
  have size := cubic_ge n m K
  have edits := limit_bound n m K
  have tape : Discrete.limit n m (logCopies n K) K ≤ limit n m K := min_le_right _ _
  unfold installCost setupCost factorCost Stream.buildTime Stream.extra
  unfold limit at *
  omega

theorem ticketCost_le (n m K : ℕ) :
    ticketCost n m K ≤ 15000000*(cubic n m K*levels (m+n) K) := by
  have bound := (Discrete.source_cost n m K).2.2
  rw [ticketCost,← drawCost_eq (by decide : 2^1 < 2^2)]
  exact (WordTable.time_le (by decide : 2^1 < 2^2) _ _).trans
    ((Nat.mul_le_mul_left 3 bound).trans_eq (by unfold cubic; ring))

theorem bitCount_le (n m r K : ℕ) :
    bitCount n m r K ≤ 700000*(cubic n m K*levels (m+n) K)+r*m := by
  obtain ⟨word,count,_⟩ := Discrete.source_cost n m K
  have cost := Nat.mul_le_mul word count
  rw [bitCount,Stream.queries]
  apply Nat.add_le_add_right
  refine cost.trans ?_
  change 42*levels (m+n) K*(16401*cubic n m K) ≤ _
  rw [show 42*levels (m+n) K*(16401*cubic n m K) =
    688842*(cubic n m K*levels (m+n) K) by ring]
  omega

theorem tableCost_le (n m r K Y : ℕ) :
    tableCost n m r (limit n m K) (bits m Y) ≤ 600000*(cubic n m K*(r*(bits m Y+1)))+20 := by
  let d := bits m Y
  let c := cubic n m K
  have size : m+n+1 ≤ c := cubic_ge ..
  have edits : limit n m K ≤ 17000*c := limit_bound ..
  have pass : passCost n m (limit n m K) ≤ 580000*c := by unfold passCost; omega
  have count : iterations d ≤ d+1 := by unfold iterations; omega
  have run := Nat.mul_le_mul count pass
  rw [show (d+1)*(580000*c) = 580000*(c*(d+1)) by ring] at run
  have row : rowCost n m (limit n m K) (iterations d)+3 ≤ 600000*(c*(d+1)) := by
    have paid : c ≤ c*(d+1) := Nat.le_mul_of_pos_right c (Nat.succ_pos d)
    unfold rowCost
    omega
  exact Nat.add_le_add_right ((Nat.mul_le_mul_left r row).trans_eq
    (show r*(600000*(c*(d+1))) = 600000*(c*(r*(d+1))) by ring)) _

/-- The score output and the final table-and-unit output both fit this
bound, uniformly in the requested row count and solve precision. -/
theorem onlineScoresCost_le (n m r K Y : ℕ) (W ε : ℝ) :
    onlineScoresCost n m r K Y W ε ≤ 80000000 * near n m r K Y W ε := by
  let c := cubic n m K
  let a := c*levels (m+n) K
  let b := c*(r*(bits m Y+1))
  have size : m+n+1 ≤ c := cubic_ge ..
  have fixed : c ≤ a := Nat.le_mul_of_pos_right _ (levels_pos ..)
  have paid : c*r ≤ b := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have req : r*(m+n+1) ≤ c*r := (Nat.mul_le_mul_left r size).trans_eq (mul_comm _ _)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at req
  have tk : ticketCost n m K ≤ 15000000*a := ticketCost_le ..
  have make : installCost n m K ≤ 60000000*c := installCost_le ..
  have sol : tableCost n m r (limit n m K) (bits m Y) ≤ 600000*b+20 := tableCost_le ..
  have eq : near n m r K Y W ε = a+b + m*prepareBits W ε := by
    unfold near
    rw [Nat.mul_add]
  rw [eq]
  unfold onlineScoresCost onlineCost work drawCost batchCost prepareCost
  rw [show m*(12*r+21) = 12*(r*m)+21*m by ring,
    show r*(4*n+36*m+36) = 4*(r*n)+36*(r*m)+36*r by ring,
    show m*(13*prepareBits W ε+63) = 13*(m*prepareBits W ε)+63*m by ring]
  omega

theorem onlineCost_le (n m r K Y : ℕ) (W ε : ℝ) :
    onlineCost n m r K Y W ε+18 ≤ 80000000 * near n m r K Y W ε := by
  have := onlineScoresCost_le n m r K Y W ε
  unfold onlineScoresCost at this
  omega

end GraphAlgorithms.Graph.Resistance
