import Algorithms.Laplacian.Sparsification.Fixed
import Algorithms.Laplacian.Variants.Grid.CheckedCost

/-! Logarithmic address and parameter bounds. Only the count of dyadic
root refinements depends on the weights. It need not be supplied. -/
noncomputable section
namespace GraphAlgorithms.Graph.Sparsification.Machine
open MatrixAlgorithms RAMLib RAMLib.Growth
open RAMLib.Parameters (width time Word)
open GraphAlgorithms.Elim GraphAlgorithms.Elim.Accelerated Resistance
variable {i r w : ℕ} {W : ℝ}

namespace Dimensions
variable (d : Dimensions)

def localWidth := 12 * (42 * levels (d.m+d.n) d.K + Nat.clog 2 (0+1) + 2)

private theorem local_log : Logarithmic size localWidth := by
  have n := args.1.poly
  have m := args.2.1.poly
  have k := args.2.2.1.poly
  have l : Logarithmic size (fun d => levels (d.m+d.n) d.K) :=
    ((Logarithmic.const 1).add (m.add n).clog).add k.clog
  exact (((l.mul 42).add (.const _)).add (.const 2)).mul 12

def required :=
  d.body.size + d.K + d.Y + (d.arena+24+2^d.localWidth+1+4*d.n) + d.count +
    (9*(bits d.m 2+1)+16) + 2^drawBits d.m d.requested d.K + bound d.scores d.m d.requested

private theorem poly : Polynomial size required := by
  have n := args.1
  have m := args.2.1
  have k := args.2.2.1
  have y := args.2.2.2
  have sizeOfCode : Polynomial size (fun d => d.body.size) := by
    exact Polynomial.const (body ⟨0,0,0,0⟩).size
  have high : Polynomial size (fun d => d.arena+24+2^d.localWidth+1+4*d.n) :=
    (((arena_word.poly.add (.const 24)).add local_log.pow_two).add (.const 1)).add
      ((Polynomial.const 4).mul n.poly)
  have countFits : Word bank (fun d => 9*(bits d.m 2+1)+16) := by
    have hb := bits_word m (.const 2)
    parameter_arith
  have radix : Polynomial size (fun d => 2^drawBits d.m d.requested d.K) :=
    ((((Polynomial.const 2).mul m.poly).mul requested_word.poly).mul k.poly).clog.pow_two
  have top : Word bank (fun d => bound d.scores d.m d.requested) := by
    have hs := scores_word
    have hj := requested_word
    unfold bound output firstTicket COO.width COO.height COO.weights COO.columns
    parameter_arith
  exact (((((((sizeOfCode.add k.poly).add y.poly).add high).add count_word.poly).add
    countFits.poly).add radix).add top.poly)

theorem space_of_required (hw : d.required < 2^w) (roots : prepareBits W (1/2)+1 < 2^w) :
    d.Space w W := by
  unfold required at hw
  have pos := Nat.two_pow_pos d.localWidth
  have lead := Nat.two_pow_pos (drawBits d.m d.requested d.K)
  refine ⟨by omega,by omega,by omega,⟨d.localWidth,?_,?_,by omega,by omega,by omega⟩,
    roots,by omega,by omega⟩
  · exact Incidence.Machine.Stream.wide_of_levels le_rfl
  unfold arena firstTicket scores
  omega

/-- The precision term measures the number of root refinements.
It is a cost parameter only. -/
def scale (W : ℝ) := d.size + (prepareBits W (1/2)+1)

theorem rooms_with (P : Driver r) (i : ℕ) {extra : Dimensions → ℕ}
    (size : Polynomial Dimensions.size extra) :
    ∃ D, ∀ (d : Dimensions) (W : ℝ),
      let w := width (d.scale W) D
      width d.size i ≤ w ∧ P.code.size < 2^w ∧ extra d < 2^w ∧ d.Space w W := by
  obtain ⟨c,cap⟩ := Parameters.fits (poly.add size)
  refine ⟨c+i+1+(P.code.size.log2+1),?_⟩
  intro d W
  let D := c+i+1+(P.code.size.log2+1)
  let w := width (d.scale W) D
  have mono : d.size.log2 ≤ (d.scale W).log2 := by
    simp only [Nat.log2_eq_log_two]
    exact Nat.log_monotone (Nat.le_add_right ..)
  have room (k : ℕ) (h : k ≤ D) : width d.size k ≤ w := by
    exact Nat.mul_le_mul h (Nat.succ_le_succ mono)
  have small : (d.scale W).log2+1 ≤ w := Nat.le_mul_of_pos_left _ (by unfold D; omega)
  have pc : P.code.size.log2+1 ≤ w :=
    (show P.code.size.log2+1 ≤ D by unfold D; omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  have enough : d.required + extra d < 2^w := cap d w (room c (by unfold D; omega))
  refine ⟨room i (by unfold D; omega),Nat.lt_log2_self.trans_le
    (Nat.pow_le_pow_right (by decide) pc),(Nat.le_add_left ..).trans_lt enough,
    space_of_required d ((Nat.le_add_right ..).trans_lt enough) ?_⟩
  exact (Nat.le_add_left _ d.size).trans_lt
    (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) small))

theorem rooms (P : Driver r) (i : ℕ) :
    ∃ D, ∀ (d : Dimensions) (W : ℝ),
      let w := width (d.scale W) D
      width d.size i ≤ w ∧ P.code.size < 2^w ∧ d.Space w W := by
  obtain ⟨D,ok⟩ := rooms_with P i (Polynomial.const 0)
  exact ⟨D,fun d W => ⟨(ok d W).1,(ok d W).2.1,(ok d W).2.2.2⟩⟩

end Dimensions

export Resistance.Request (spread spread_bound)

/-- One program for all graph sizes, confidence levels, weights and
target accuracies. No spectral bounds, supplied factor or solve schedule
occur in the request. -/
theorem verified : ∃ (r : ℕ) (code : Online.Flat.Program r) (D i : ℕ),
    ∀ {n m K Y : ℕ} (G : Graph n m) (ε : ℝ), G.PositiveConnected → 1 < n →
      0 < K → 0 < ε → ε ≤ 1/2 → 1/ε ≤ Y →
      let d : Dimensions := ⟨n,m,K,Y⟩
      Correct code (width (d.scale (spread G)) D) (Driver.clock d i (spread G)) G K Y ε := by
  obtain ⟨r,i,P,compiled⟩ := Driver.compile
  obtain ⟨D,space⟩ := Dimensions.rooms P i
  refine ⟨r,P.list,D,i,?_⟩
  intro n m K Y G ε connected hn hk he small inv
  let d : Dimensions := ⟨n,m,K,Y⟩
  obtain ⟨s,pc,fit⟩ := space d (spread G)
  exact P.correct compiled d G fit s pc connected hn hk he small inv (spread_bound G)

end GraphAlgorithms.Graph.Sparsification.Machine
