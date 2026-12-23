import Algorithms.Laplacian.Sparsification.Fixed
import Algorithms.Laplacian.Variants.Grid.CheckedCost

/-! Logarithmic address and parameter bounds. Only the count of dyadic
root refinements depends on the weights. It need not be supplied. -/
noncomputable section
namespace GraphAlgorithms.Graph.Sparsification.Machine
open MatrixAlgorithms RAMLib RAMLib.Growth
open RAMLib.Parameters (width time Word)
open GraphAlgorithms.Elim GraphAlgorithms.Elim.Accelerated
open Resistance hiding width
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

theorem code_poly : Polynomial size (fun d => d.body.size) :=
  Polynomial.const (body ⟨0,0,0,0⟩).size

private theorem poly : Polynomial size required := by
  have n := args.1
  have m := args.2.1
  have k := args.2.2.1
  have y := args.2.2.2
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
  exact (((((((code_poly.add k.poly).add y.poly).add high).add count_word.poly).add
    countFits.poly).add radix).add top.poly)

theorem space_of_required (hw : d.required < 2^w) :
    d.Space w := by
  unfold required at hw
  have pos := Nat.two_pow_pos d.localWidth
  have lead := Nat.two_pow_pos (drawBits d.m d.requested d.K)
  refine ⟨by omega,by omega,by omega,⟨d.localWidth,?_,?_,by omega,by omega,by omega⟩,
    by omega,by omega⟩
  · exact Incidence.Machine.Stream.wide_of_levels le_rfl
  unfold arena firstTicket scores
  omega

theorem rooms_with (length i : ℕ) {extra : Dimensions → ℕ}
    (size : Polynomial Dimensions.size extra) :
    ∃ D, ∀ (d : Dimensions) (w : ℕ), width d.size D ≤ w →
      width d.size i ≤ w ∧ length < 2^w ∧ extra d < 2^w ∧ d.Space w := by
  obtain ⟨c,cap⟩ := Parameters.fits (poly.add size)
  refine ⟨c+i+1+(length.log2+1),?_⟩
  intro d w wide
  let D := c+i+1+(length.log2+1)
  have room (k : ℕ) (h : k ≤ D) : width d.size k ≤ w :=
    (Parameters.width_mono h).trans wide
  have pc : length.log2+1 ≤ w :=
    (show length.log2+1 ≤ D by unfold D; omega).trans ((Nat.le_mul_of_pos_right _ (by omega)).trans wide)
  have enough : d.required + extra d < 2^w := cap d w (room c (by unfold D; omega))
  exact ⟨room i (by unfold D; omega),Nat.lt_log2_self.trans_le
    (Nat.pow_le_pow_right (by decide) pc),(Nat.le_add_left ..).trans_lt enough,
    space_of_required d ((Nat.le_add_right ..).trans_lt enough)⟩

theorem rooms (P : Driver r) (i : ℕ) :
    ∃ D, ∀ d : Dimensions,
      let w := width d.size D
      width d.size i ≤ w ∧ P.code.size < 2^w ∧ d.Space w := by
  obtain ⟨D,ok⟩ := rooms_with P.code.size i (Polynomial.const 0)
  refine ⟨D,fun d => ?_⟩
  obtain ⟨wide,pc,_,space⟩ := ok d _ le_rfl
  exact ⟨wide,pc,space⟩

end Dimensions

export Resistance.Request (spread spread_bound)

/-- One program for all graph sizes, confidence levels, weights and
target accuracies. No spectral bounds, supplied factor or solve schedule
occur in the request. -/
theorem verified : ∃ (r : ℕ) (code : Online.Flat.Program r) (D i literals : ℕ),
    ∀ {n m K Y : ℕ} (G : Graph n m) (ε : ℝ), G.PositiveConnected → 1 < n →
      0 < K → 0 < ε → ε ≤ 1/2 → 1/ε ≤ Y →
      let d : Dimensions := ⟨n,m,K,Y⟩
      let w := width d.size D
      Correct code w (Request.Driver.cachedTime d i literals (d.fuel (spread G)) 15) G K Y ε ∧
      Budget code w (request G K Y) d.coins := by
  obtain ⟨vn,em,hk,hy⟩ := Dimensions.args
  have plan := Dimensions.metered (f := id) (R := Dimensions.Space)
    vn em hk hy (fun _ _ s => s)
  obtain ⟨i,literals,P,compiled,queries⟩ := Request.Driver.compileMetered plan
  obtain ⟨D,space⟩ := Dimensions.rooms P i
  refine ⟨_,P.list 21,D,i,literals,?_⟩
  intro n m K Y G ε connected hn hk he small inv
  let d : Dimensions := ⟨n,m,K,Y⟩
  let w := width d.size D
  obtain ⟨s,pc,fit⟩ := space d
  obtain ⟨two,vertices,cap,_⟩ := fit.small
  have ref := d.reference G fit connected hn hk he small inv (spread_bound G) two
  refine ⟨P.correctCached d G 21 (Answer G d.requested w ε) (d.fuel (spread G))
    compiled vertices fit.confidence fit.accuracy cap fit.code s pc two ref,?_⟩
  intro wide
  exact queries d w wide s fit (P.out 21)
    (measure_spec d G P.room vertices fit.confidence fit.accuracy cap) pc

end GraphAlgorithms.Graph.Sparsification.Machine
