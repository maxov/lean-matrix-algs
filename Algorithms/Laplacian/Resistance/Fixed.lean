import Algorithms.Laplacian.Resistance.QueryCompiler

/-! One fixed fair-bit program for reusable resistance queries. The
word width depends only on n, m, K and Y. Root refinement uses field
arithmetic and contributes to the time bound. -/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance.Request
open MatrixAlgorithms RAMLib RAMLib.Growth Elim
variable {n m r i : ℕ}

namespace Dimensions
variable (d : Dimensions) (W : ℝ)

def required :=
  width d.n d.m d.count d.K d.Y (batchEnd d.n d.m d.count)

private theorem logarithmic : Logarithmic size required := by
  have n := args.1.poly
  have m := args.2.1.poly
  have k := args.2.2.1.poly
  have rows := count_word.poly
  have steps := (bits_word args.2.1 args.2.2.2).poly
  have endAt := (batchEnd_word args.1 args.2.1 count_word).poly
  have small := (((((n.add m).add rows).add steps).add endAt).add (.const 2))
  have l : Logarithmic size (fun x => levels (x.m+x.n) x.K) :=
    ((Logarithmic.const 1).add (m.add n).clog).add k.clog
  have high := ((l.mul 42).add (.const 2)).mul 12
  have low := (small.log.add (.const 1)).mul 8
  simpa only [required,width,factorWidth,Cslib.WordRAM.logWidth,Nat.log2_eq_log_two] using!
    (high.max low).add (.const 1)

theorem rooms_for (pcSize : ℕ) (i : ℕ) :
    ∃ k, ∀ (d : Dimensions),
      let w := Parameters.width d.size k
      Parameters.width d.size i ≤ w ∧ pcSize < 2^w ∧ d.build.size < 2^w ∧
      d.required ≤ w ∧ d.size < 2^w := by
  obtain ⟨c,cap⟩ := logarithmic
  let k := c+i+21+(pcSize.log2+1)
  refine ⟨k,?_⟩
  intro d
  let w := Parameters.width d.size k
  have one : k ≤ w := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have code : d.build.size < 2^21 := by
    change 12+(allPairs d.n d.m d.count d.K d.Y).size < 2^21
    have := allPairs_size d.n d.m d.count d.K d.Y
    omega
  have pc : pcSize.log2+1 ≤ w := (show _ ≤ k by unfold k; omega).trans one
  have large : d.size.log2+1 ≤ w := Nat.le_mul_of_pos_left _ (by unfold k; omega)
  exact ⟨Parameters.width_mono (show i ≤ k by unfold k; omega),
    Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) pc),
    code.trans_le (Nat.pow_le_pow_right (by decide) ((show 21 ≤ k by unfold k; omega).trans one)),
    (cap d).trans (Parameters.width_mono (show c ≤ k by unfold k; omega)),
    Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) large)⟩

theorem rooms (D : Driver r) (i : ℕ) :
    ∃ k, ∀ (d : Dimensions),
      let w := Parameters.width d.size k
      Parameters.width d.size i ≤ w ∧ D.code.size < 2^w ∧ d.build.size < 2^w ∧
      d.required ≤ w ∧ d.size < 2^w := rooms_for D.code.size i

/-- All setup, source and execution overheads charged to a polylogarithmic
multiple of the near-linear family bound. -/
theorem clock_le (i : ℕ) :
    Driver.clock d i (d.fuel W) ≤ 80000028 * Parameters.time d.size i *
      near d.n d.m d.count d.K d.Y W d.tolerance := by
  let a := Parameters.time d.size i
  let b := near d.n d.m d.count d.K d.Y W d.tolerance
  have big : 1 ≤ a := Parameters.one_le_time
  have bound : d.fuel W ≤ 12+80000000*b := Nat.add_le_add_left (onlineCost_le ..) 12
  have pos : 1 ≤ b := by
    have l := levels_pos (d.m+d.n) d.K
    have base := cubic_ge d.n d.m d.K
    unfold b near
    apply Nat.le_trans _ (Nat.le_add_right ..)
    exact Nat.mul_pos (by omega) (by omega)
  have cost := Nat.mul_le_mul_left a bound
  have paid : a ≤ a*b := Nat.le_mul_of_pos_right _ pos
  rw [Nat.mul_add,Nat.mul_left_comm a 80000000] at cost
  change 15+(a*d.fuel W+a) ≤ 80000028*a*b
  rw [Nat.mul_assoc 80000028]
  omega

end Dimensions

/-- From the graph and two integer words, construct a resident table
accurate to relative tolerance 1/Y simultaneously for every pair.
The only failure term is 5/K and includes timeout and machine errors. -/
theorem verified : ∃ (r : ℕ) (le : 32 ≤ r) (code : Online.Flat.Program r) (k i : ℕ),
    ∀ {n m K Y : ℕ} (G : Graph n m) (h : G.PositiveConnected), 0 < K → 0 < Y →
      let d : Dimensions := ⟨n,m,K,Y⟩
      let w := Parameters.width d.size k
      Correct le code w (Driver.clock d i (d.fuel (spread G))) G K Y
        (returned h d.count w d.tolerance) (5/K) ∧
        BitBudget code w (request G K Y) d := by
  obtain ⟨r,i,S,impl⟩ := Stages.compile
  let D := S.driver
  obtain ⟨k,room⟩ := Dimensions.rooms D i
  refine ⟨r,D.enough,D.list 23,k,i,?_⟩
  intro n m K Y G h hk hy
  let d : Dimensions := ⟨n,m,K,Y⟩
  let w := Parameters.width d.size k
  obtain ⟨wide,pc,fit,hw,small⟩ := room d
  obtain ⟨space,_,two⟩ := allocation le_rfl hw
  change d.n+d.m+d.K+d.Y < 2^Parameters.width d.size k at small
  have acc : d.Y < 2^w := by unfold w; omega
  have cap := space.large
  have pos := Nat.two_pow_pos (factorWidth d.n d.m d.K)
  unfold batchEnd batchBase tapeBase at cap
  have hn : d.n < 2^w := by unfold w; omega
  have hK : d.K < 2^w := by unfold w; omega
  have fit' : COO.width d.m+2 < 2^w := by unfold w; omega
  exact ⟨D.correct d G 23 _ _ (S.compiled impl) hn hK acc fit' fit wide pc two
      (d.reference G h hk hy (spread_bound G) space acc fit two),
    fun q => S.limit d G impl hy (measure_spec d G D.room hn hK acc fit') space acc wide pc q,
    bitCount_le ..⟩

end GraphAlgorithms.Graph.Resistance.Request
