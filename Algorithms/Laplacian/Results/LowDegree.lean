import Algorithms.Laplacian.Solve.Theory.Connected
import Algorithms.Laplacian.Factor.LowDegree.Rates
import Algorithms.Machine.Randomness.Online.Expectation

/-! Kyng–Sachdeva Appendix B for fresh random words and fair bits.
Every supported output, including a fallback, satisfies the sparsity bound. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section
open Setup MatrixAlgorithms.SparseFactor
variable {n m : ℕ} {δ η : ℝ}

def valid (n m w : ℕ) (δ η : ℝ) (a : Flat.Exit 24) :=
  Triangular n w a ∧ (triSize n w a:ℝ) ≤ 1000000*leading n m δ η

/-- Paper parameters. The prelude uses η/2 for the split count to
absorb the change in the conditional barrier growth. -/
def sourceFor (kind : Words.Source) (n m : ℕ) (δ η : ℝ) := device kind n m δ (η/2) 1
def initial (G : Graph n m) (δ η : ℝ) := Setup.start G 0 δ η 1
def time (kind : Words.Source) (n m : ℕ) (δ η : ℝ) := budget kind n m δ (η/2)
def run (G : Graph n m) (kind : Words.Source) (δ η : ℝ) (t : ℕ) :=
  Online.run (step kind n m δ (η/2)) t (initial G δ η)
def finite (G : Graph n m) (kind : Words.Source) (δ η : ℝ) :=
  bounded (sourceFor kind n m δ η) code 7 0 (initial G δ η) n (time kind n m δ η)
def bad (G : Graph n m) (η : ℝ) (w : ℕ) (a : Flat.Exit 24) :=
  failureIndicator (Approx G η w a)

structure Result (G : Graph n m) (kind : Words.Source) (δ η : ℝ) : Prop where
  positive : 0 < η
  program : let src := sourceFor kind n m δ η
    let hr := pos n δ (half_pos positive)
    let r := Setup.copies n δ (η/2)
    let k := confidence n δ
    Contract (step kind n m δ (η/2)) (initial G δ η) (Low.run (active n) (lapStart G r hr))
      (Rep G hr src.width) (time kind n m δ η) (2*calls n m r k)
      (time kind n m δ η) (loss n m r k (Setup.risk n m δ (η/2)))
  terminates : AlmostSure (step kind n m δ (η/2)) (initial G δ η)
  mean : Expected (step kind n m δ (η/2)) (initial G δ η) (fun _ t _ => t) (time kind n m δ η)
  queries : let src := sourceFor kind n m δ η
    Expected (step kind n m δ (η/2)) (initial G δ η) (fun _ _ q => (q*src.calls:ℕ))
      (3600000*src.calls*leading n m δ η)
  cost : let src := sourceFor kind n m δ η
    (↑(time kind n m δ η+src.cost+Fallback.time n):ℝ) ≤
      1200000000*loadFactor src 0*leading n m δ η
  sparse : ∀ t, ∀ z ∈ (run G kind δ η t).support, ∀ a, z.result = some a →
    valid n m (sourceFor kind n m δ η).width δ η a
  exactFailure : Expected (step kind n m δ (η/2)) (initial G δ η)
    (fun a _ _ => bad G η (sourceFor kind n m δ η).width a) (1/(n:ℝ)^δ)
  joint : (run G kind δ η (time kind n m δ η)).expectReal
    (fun z => z.result.elim 1 (bad G η (sourceFor kind n m δ η).width)) ≤ 1/(n:ℝ)^δ
  fallback : Fallback.Fits (sourceFor kind n m δ η) n
  always : ∀ a ∈ (finite G kind δ η).support, valid n m (sourceFor kind n m δ η).width δ η a
  boundedFailure : (finite G kind δ η).expectReal
    (bad G η (sourceFor kind n m δ η).width) ≤ 1/(n:ℝ)^δ

theorem Result.word_time {G : Graph n m} (h : Result G .word δ η) :
    (time .word n m δ η : ℝ) ≤ 12000000000 * leading n m δ η := by
  let s := sourceFor .word n m δ η
  have le : time .word n m δ η ≤ time .word n m δ η+s.cost+Fallback.time n := by omega
  refine (Nat.cast_le.mpr le).trans (h.cost.trans_eq ?_)
  change 1200000000*(↑(10:ℕ):ℝ)*_ = _
  norm_num

theorem factorization (G : Graph n m) (kind : Words.Source) (hn : 1 < n) (hm : n ≤ 2*m)
    (hd : 1 < δ) (he : 0 < η) (half : η ≤ 1/2) : Result G kind δ η := by
  let src := sourceFor kind n m δ η
  let k := confidence n δ
  let r := Setup.copies n δ (η/2)
  let W := (m+n)*r*(1+Nat.clog 2 n)
  have hk : 0 < k := Nat.two_pow_pos _
  have hp := half_pos he
  have hr := pos n δ hp
  have c := execution G kind hn δ he
  have big : (W:ℝ) ≤ 200000*leading n m δ η := leading_low hm hd he half
  have dim : n ≤ W := (Nat.le_add_left _ _).trans
    ((Nat.le_mul_of_pos_right _ hr).trans (Nat.le_mul_of_pos_right _ (by omega)))
  have sparse : (↑(n+Low.limit n m r):ℝ) ≤ 1000000*leading n m δ η := by
    have h : n+Low.limit n m r ≤ 5*W := by change n+4*W ≤ 5*W; omega
    refine (Nat.cast_le.mpr h).trans ?_
    push_cast; linarith
  have validRep : ∀ z a, Rep G hr src.width z a → valid n m src.width δ η a := by
    rintro z a ⟨path,F,_,⟨C,enc,le⟩,out⟩
    have read : Reads src.width a F C := ⟨out,enc⟩
    refine ⟨⟨_,decompose read⟩,?_⟩
    rw [reads_size read]
    exact (Nat.cast_le.mpr (le.trans (Nat.add_le_add_left (Low.draw_bound path) _))).trans sparse
  let f (z : Store (n+1)) := failureIndicator (Spectral G η z)
  have ok : ∀ z a, Rep G hr src.width z a → bad G η src.width a ≤ f z := by
    rintro z a ⟨_,F,rep,⟨C,enc,_⟩,out⟩
    have good (h : Spectral G η z) : Approx G η src.width a :=
      ⟨_,decompose (F := F) (C := C) ⟨out,enc⟩,
        Laplacian.matrix_bound G enc (Laplacian.factor_approx G rep h)⟩
    unfold bad f failureIndicator
    split_ifs <;> first | norm_num1; done | grind
  have nn : ∀ z, 0 ≤ f z := by intro; unfold f failureIndicator; split <;> simp
  have hi : ∀ a, bad G η src.width a ≤ 1 := by intro; unfold bad failureIndicator; split <;> simp
  have tail : Low.run (active n) (lapStart G r hr) f ≤ 1/(k:ℝ) := by
    apply Low.spectral G he half hr hk
    refine le_trans (le_of_eq ?_) (copiesFor_le n k hp)
    rw [div_div_eq_mul_div]
    ring
  have le := failure hn m δ hp
  have fb : Fallback.Fits src n :=
    (source_spec kind n m (precision 1) (exponent n δ) hr).2.2.2.1
  refine ⟨he,c,c.terminates,c.mean_time.expected,?_,?_,?_,?_,?_,fb,?_,?_⟩
  · obtain ⟨μ,lo,cost,lim⟩ := c.expected_draws
    refine ⟨μ,lo,cost.trans ?_,lim⟩
    have e : 2*calls n m r k*src.calls ≤ 18*src.calls*W := by
      have a : calls n m r k ≤ 9*W := sample_bound (size hn m δ hp).2
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 a)).trans_eq (by ring)
    refine (Nat.cast_le.mpr e).trans ?_
    push_cast
    exact (mul_le_mul_of_nonneg_left big (by positivity : (0:ℝ) ≤ 18*src.calls)).trans_eq (by ring)
  · refine (Nat.cast_le.mpr (time_bound kind hn m δ hp)).trans ?_
    change (↑(6000*loadFactor src 0*W):ℝ) ≤ _
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left big (by positivity : (0:ℝ) ≤ 6000*loadFactor src 0)).trans_eq
      (by ring)
  · intro t z hz a e
    obtain ⟨i,rep⟩ := c.support hz e
    exact validRep i a rep
  · apply Online.expected (by intros; unfold bad failureIndicator; split <;> simp)
    intro t
    refine (c.completed f _ nn ok t).trans (tail.trans ?_)
    apply one_div_le_one_div_of_le (by positivity)
    have : 8*(n:ℝ)^δ ≤ k := large hn δ
    linarith [show 0 < (n:ℝ)^δ by positivity]
  · exact (c.deadline f _ nn hi ok _ le_rfl).trans ((add_le_add tail le_rfl).trans le)
  · apply c.well_formed _ _ _ validRep
    have read := blank_reads fb
    refine ⟨⟨_,decompose read⟩,?_⟩
    rw [reads_size read]
    have small : Schur.nnz (1 : Schur.Mat n) ≤ n := by
      simpa [Schur.lower] using Schur.lower_nnz ([] : List (Edit n))
    exact (Nat.cast_le.mpr (small.trans (Nat.le_add_right _ _))).trans sparse
  exact (c.bounded f _ nn hi ok _).trans ((add_le_add tail le_rfl).trans le)

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot

namespace GraphAlgorithms.Elim.Incidence.Machine.Exact
open RAMLib

/-- Kyng–Sachdeva, Appendix B. Every completed factor has the claimed
size. Missing the word-time bound or violating the simultaneous spectral
sandwich has joint probability at most 1/n^δ. -/
theorem theoremB1 {n m : ℕ} (G : Graph n m) (kind : Words.Source)
    (conn : G.PositiveConnected) (hn : 1 < n)
    {δ η : ℝ} (hd : 1 < δ) (he : 0 < η) (half : η ≤ 1/2) :
    LowPivot.Result G kind δ η :=
  LowPivot.factorization G kind hn (Radix.vertices_le G (conn.covers hn)) hd he half

end GraphAlgorithms.Elim.Incidence.Machine.Exact
