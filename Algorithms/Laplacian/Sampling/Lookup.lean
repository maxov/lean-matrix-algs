import Algorithms.Machine.Algebraic.Stride
import Algorithms.Laplacian.Elimination.Theory.Incidence.ScanTail
import Algorithms.Laplacian.Sampling.Quantile.Bucket.Run
import Algorithms.Machine.Randomness.Online.Weighted.Cost
import Mathlib.Algebra.Order.Floor.Semifield

/-! Use the existing equal-mass table for the first random digit. The
fixed register holding that digit survives the lookup. Reconstruct its
endpoints for the shared acceptance test and refinement loop. -/
namespace GraphAlgorithms.Quantile.Machine.Bucket.Online
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online RAMLib.Random GraphAlgorithms.Elim.Incidence
noncomputable section
variable {n p : ℕ} {s : RAMLib.Online.Source} {x : D} {v : Vec n}

def prepare : Block :=
  .seq (.op (.alu .wordMul 8 ![17,2])) <| .seq (.op (.alu .wordDiv 8 ![8,5])) <|
  .seq (.op (.alu .toField 13 ![17])) <| .seq (.op (.alu .toField 12 ![5]))
    (.op (.alu .div 13 ![13,12]))

def fast : Block := .seq prepare (.seq (weightedWith Stride.seek) Weighted.endpoints)

def work (v : Vec n) (i : Fin n) := 7*min (skips v i) (Stride.cap n)+50

theorem cap (v : Vec n) (i : Fin n) : work v i+3 ≤ Weighted.retryCost n := by
  classical
  have le : skips v i ≤ n := (Finset.card_filter_le ..).trans (by simp)
  unfold work Weighted.retryCost
  omega

structure Index (s : RAMLib.Online.Source) (p : ℕ) (v : Vec n) (x : D) : Prop
    extends Weighted.Input s p v x where
  zero : x.regs 0 = .inl 0
  positive : ∀ i, 0 < v i
  table : Table v (base p n) x
  room : p+4*n+3 < 2^s.width
  mul : 2^s.bits*n < 2^s.width

theorem prepare_spec (h : Index s p v x) (j : s.Digit) :
    ∃ y, Exec s.width prepare (x.set 17 (.inl j.val)) y 5 ∧
      y.regs 8 = .inl (bucket ⟨_,unit j⟩ n) ∧ y.regs 13 = .inr (point j) := by
  have eq : bucket ⟨_,unit j⟩ n = j.val*n/(2^s.bits) := by
    change ⌊(j.val:ℝ)/(↑(2^s.bits:ℕ):ℝ)*n⌋₊ = _
    rw [div_mul_eq_mul_div,← Nat.cast_mul,Nat.floor_div_eq_div]
  rw [eq]
  have room := h.room
  have top := j.isLt.trans s.fits
  have fit := (Nat.mul_le_mul_right n j.isLt.le).trans_lt h.mul
  have nz : (↑(2^s.bits:ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos _).ne'
  exact ⟨_,thenDo 4 (exec_wordMul (i := j.val) (j := n) rfl (by exact h.size) top (by omega) fit) <|
    thenDo 3 (exec_wordDiv (i := j.val*n) rfl (by exact h.radix) fit s.fits (Nat.two_pow_pos _)) <|
    thenDo 2 (exec_toField (i := j.val) rfl top) <|
    thenDo 1 (exec_toField (by exact h.radix) s.fits) (exec_div (x := (j.val:ℝ)) rfl rfl nz),
    rfl,rfl⟩

theorem lookup (h : Index s p v x) : Weighted.Fast h.toInput fast (work v) := by
  intro j
  obtain ⟨y,prep,idx,ticket⟩ := prepare_spec h j
  have f := Frame.scratch prep.within {8,12,13} (by decide)
  have keep : Weighted.Scratch x y :=
    (Weighted.draw_frame (s := s) x j).trans (Frame.scratch prep.within _ (by decide))
  have hy := h.toInput.keep keep
  let i := h.toInput.law.draw j
  have bin : InBin v (point j) i := by
    rw [InBin,last]
    exact h.toInput.mass j
  have sum : y.regs 7 = .inr (cum v n) := by rw [last]; exact hy.total
  have search : Search s.width p Stride.seek v ⟨_,unit j⟩ i
      (7*min (skips v i) (Stride.cap n)+12) := by
    intro a l bounds base mem key left lo cost
    obtain ⟨t,run,out⟩ := Stride.seek_spec (v := cdf v) bounds.one bounds.len base mem
      key left h.room lo i.isLt (fun b => cut v h.positive bin b.val)
    exact ⟨_,run.mono (by omega),out⟩
  obtain ⟨z,run,out⟩ := weighted_with (u := ⟨_,unit j⟩) (i := i) search ⟨hy.one,hy.size⟩
    ((keep.reg 0 (by decide)).trans h.zero) hy.ptr hy.cdf
    (fun k hk => (congrFun keep.mem_eq _).trans (h.table k hk))
    sum idx ticket h.positive bin h.room
  have g := Frame.scratch run {8,9,10,11,12,13,14} (by decide)
  obtain ⟨t,endpt,l,u⟩ := Weighted.endpoints_spec (x := z) j
    ((g.reg 1 (by decide)).trans hy.one) ((g.reg 5 (by decide)).trans hy.radix)
    ((g.reg 17 (by decide)).trans (f.reg 17 (by decide)))
  have all : ExecWithin s.width fast (x.set 17 (.inl j.val)) t (work v i) :=
    (prep.within.seq (run.seq endpt.within)).mono (by unfold work; omega)
  exact ⟨_,all,(Weighted.draw_frame (s := s) x j).trans (Frame.scratch all _ (by decide)),l,u,
    (Frame.saved endpt.within 8 (by decide)).trans out⟩

theorem mean_search (h : Index s p v x) (hn : 0 < n) :
    h.toInput.law.payoff (fun i => ↑(work v i)) ≤ 57 := by
  have eq : h.toInput.law.payoff (fun i => (work v i:ℝ)) ≤
      7 * h.toInput.law.payoff (fun i => (skips v i:ℝ)) + 50 := by
    refine le_trans (b := h.toInput.law.payoff (fun i => (↑(7*skips v i+50:ℕ):ℝ))) ?_ ?_
    · refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_
        (sub_nonneg.mpr (h.toInput.law.bin i).valid)
      exact Nat.cast_le.mpr (by unfold work; omega)
    apply le_of_eq
    simp only [Partition.payoff,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,mul_add,
      Finset.sum_add_distrib,← Finset.sum_mul,h.toInput.law.total,one_mul]
    rw [Finset.mul_sum]
    simp_rw [mul_left_comm _ (7:ℝ)]
  have le : h.toInput.law.payoff (fun i => (skips v i:ℝ)) ≤ 1 := by
    simp only [Partition.payoff,Weighted.Input.law,weighted_width]
    exact expected_skips v h.positive hn
  linarith

end
end GraphAlgorithms.Quantile.Machine.Bucket.Online
