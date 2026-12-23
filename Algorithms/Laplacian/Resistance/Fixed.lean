import Algorithms.Laplacian.Resistance.Schedule
import Algorithms.Laplacian.Resistance.Verified

/-! One fixed fair-bit program for reusable resistance queries. The
logarithmic word width depends on the number of dyadic refinements,
which is a cost parameter and does not occur in the request. -/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance.Request
open MatrixAlgorithms RAMLib RAMLib.Growth Elim
variable {n m r i : ℕ}

/-- Maximum normalized edge weight rounded up, with a floor of one. -/
def spread (G : Graph n m) : ℕ :=
  max 1 (Finset.univ.sup (fun e => ⌈G.weight e / G.unitWeight⌉₊))

theorem spread_bound (G : Graph n m) (e) :
    G.weight e ≤ spread G * G.unitWeight := by
  apply (div_le_iff₀ G.unitWeight_pos).mp
  refine (Nat.le_ceil _).trans (Nat.cast_le.mpr ?_)
  exact (Finset.le_sup (f := fun i => ⌈G.weight i / G.unitWeight⌉₊)
    (Finset.mem_univ e)).trans (le_max_right ..)

namespace Dimensions
variable (d : Dimensions) (W : ℝ)

def scale := d.size + prepareBits W d.tolerance

def required :=
  width d.n d.m d.count d.K d.Y (batchEnd d.n d.m d.count) W d.tolerance

private def measureSize (x : Dimensions × ℝ) := x.1.scale x.2

private theorem promote {f : Dimensions → ℕ} (h : Polynomial size f) :
    Polynomial measureSize (fun x => f x.1) := by
  obtain ⟨k,h⟩ := h
  refine ⟨k,fun x => (h x.1).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ ?_)))⟩
  simp only [measureSize,scale,Nat.log2_eq_log_two]
  exact Nat.log_monotone (Nat.le_add_right ..)

private theorem logarithmic : Logarithmic measureSize (fun x => x.1.required x.2) := by
  have n := promote args.1.poly
  have m := promote args.2.1.poly
  have k := promote args.2.2.1.poly
  have rows := promote count_word.poly
  have steps := promote (bits_word args.2.1 args.2.2.2).poly
  have endAt := promote (batchEnd_word args.1 args.2.1 count_word).poly
  have prec : Polynomial measureSize (fun x => prepareBits x.2 x.1.tolerance) :=
    Polynomial.input.mono (fun _ => Nat.le_add_left ..)
  have small := ((((((n.add m).add rows).add steps).add endAt).add prec).add (.const 2))
  have l : Logarithmic measureSize (fun x => levels (x.1.m+x.1.n) x.1.K) :=
    ((Logarithmic.const 1).add (m.add n).clog).add k.clog
  have high := ((l.mul 42).add (.const 2)).mul 12
  have low := (small.log.add (.const 1)).mul 8
  simpa only [required,width,factorWidth,Cslib.WordRAM.logWidth,Nat.log2_eq_log_two] using
    (high.max low).add (.const 1)

theorem rooms (D : Driver r) (i : ℕ) :
    ∃ k, ∀ (d : Dimensions) (W : ℝ),
      let w := Parameters.width (d.scale W) k
      Parameters.width d.size i ≤ w ∧ D.code.size < 2^w ∧ d.build.size < 2^w ∧
      d.required W ≤ w ∧ d.size < 2^w := by
  obtain ⟨c,cap⟩ := logarithmic
  let k := c+i+21+(D.code.size.log2+1)
  refine ⟨k,?_⟩
  intro d W
  let w := Parameters.width (d.scale W) k
  have mono : d.size.log2 ≤ (d.scale W).log2 := by
    simp only [Nat.log2_eq_log_two]
    exact Nat.log_monotone (Nat.le_add_right ..)
  have one : k ≤ w := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have code : d.build.size < 2^21 := by
    change 12+(allPairs d.n d.m d.count d.K d.Y).size < 2^21
    have := allPairs_size d.n d.m d.count d.K d.Y
    omega
  have pc : D.code.size.log2+1 ≤ w := (show _ ≤ k by unfold k; omega).trans one
  have large : (d.scale W).log2+1 ≤ w := Nat.le_mul_of_pos_left _ (by unfold k; omega)
  exact ⟨Nat.mul_le_mul (show i ≤ k by unfold k; omega) (Nat.succ_le_succ mono),
    Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) pc),
    code.trans_le (Nat.pow_le_pow_right (by decide) ((show 21 ≤ k by unfold k; omega).trans one)),
    (cap (d,W)).trans (Parameters.width_mono (show c ≤ k by unfold k; omega)),
    Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) ((Nat.succ_le_succ mono).trans large))⟩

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
      let w := Parameters.width (d.scale (spread G)) k
      Correct le code w (Driver.clock d i (d.fuel (spread G))) G K Y
        (returned h d.count w d.tolerance) (5/K) := by
  obtain ⟨r,i,D,compiled⟩ := Driver.compile Dimensions.uniform
  obtain ⟨k,room⟩ := Dimensions.rooms D i
  refine ⟨r,D.enough,D.list 23,k,i,?_⟩
  intro n m K Y G h hk hy
  let d : Dimensions := ⟨n,m,K,Y⟩
  let w := Parameters.width (d.scale (spread G)) k
  obtain ⟨wide,pc,fit,hw,small⟩ := room d (spread G)
  obtain ⟨space,prec,_,two⟩ := allocation le_rfl hw
  unfold Dimensions.size at small
  have acc : d.Y < 2^w := by unfold w; omega
  have cap := space.large
  have pos := Nat.two_pow_pos (factorWidth d.n d.m d.K)
  unfold batchEnd batchBase tapeBase at cap
  exact D.correct (w := Parameters.width (d.scale (spread G)) k) d G 23 _ _ compiled (by omega) (by omega) acc (by omega) fit wide pc two
    (d.reference G h hk hy (spread_bound G) space prec acc fit two)

end GraphAlgorithms.Graph.Resistance.Request
