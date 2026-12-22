import Algorithms.Matrix.Order.MaskInput
import Algorithms.Matrix.Order.WeightedSplit

/-! Weight the input and filter the output with the same mask.
Inactive rows contribute no mass and cannot be marked in the result. -/
noncomputable section
namespace MatrixAlgorithms.Tournament
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {n p q z w r : ℕ} {s t : D} {x d m : Vec n}

def maskedSplit : Block :=
  .seq maskInput <| .seq splitAt <| .seq (.op (.copy 5 22)) applyMask

def maskedTime (n : ℕ) := splitTime n+27*n+9

theorem maskedSplit_spec (h : Bounds s n) (zero : s.regs 0 = .inl 0)
    (out : s.regs 22 = .inl z) (mask : s.regs 23 = .inl p)
    (src : s.regs 5 = .inl q) (key : s.regs 18 = .inl r)
    (ml : p+n ≤ z) (dl : q+n ≤ z) (xl : r+n ≤ z) (room : z+6*n+1 < 2^w)
    (mv : Holds s p m) (dv : Holds s q d) (xv : Holds s r x)
    (nn : ∀ i, 0 ≤ (m*d) i) (pos : 0 < ∑ i, (m*d) i) :
    ∃ t, ExecWithin w maskedSplit s t (maskedTime n) ∧
      Holds t z (m * splitMask x (m*d)) ∧ Outside s t z (6*n+1) := by
  have wide : 2 < 2^w := by
    have : 0 < n := by
      by_contra! bad
      obtain rfl := Nat.eq_zero_of_le_zero bad
      simp at pos
    omega
  obtain ⟨u,start,left,right,weights,keys,fr⟩ := maskInput_spec h out mask src key ml dl xl
    (by omega : z+n+n < 2^w) mv dv xv
  have head : Bounds u n :=
    ⟨(Frame.saved start 1 (by decide)).trans h.one,(Frame.saved start 2 (by decide)).trans h.len⟩
  obtain ⟨v,go,data,_,keep⟩ := splitAt_spec head ((Frame.saved start 0 (by decide)).trans zero)
    left right weights keys le_rfl wide (by omega) nn pos
  have run : ExecWithin (M := real) w (.seq maskInput splitAt : Block) s v _ := start.seq go
  have base := (Frame.saved run 22 (by decide)).trans out
  have read := exec_copy (dst := 5) base (by omega : z < 2^w)
  let a := v.set 5 (.inl z)
  have hd : Bounds a n :=
    ⟨(Frame.saved run 1 (by decide)).trans h.one,(Frame.saved run 2 (by decide)).trans h.len⟩
  have mem (j) (hj : j < z ∨ z+(6*n+1) ≤ j) : a.mem j = s.mem j :=
    (keep j (by omega) (by omega)).trans (fr j (by omega))
  have active : Holds a p m := fun i => (mem _ (by omega)).trans (mv i)
  obtain ⟨t,finish,val,rest⟩ := applyMask_spec (q := z) hd base
    ((Frame.saved run 23 (by decide)).trans mask) rfl ml (.inr rfl) (by omega : z+n < 2^w)
    active data
  refine ⟨t,(start.seq (go.seq (read.within.seq finish))).mono ?_,val,
    fun i hi => (rest i (by omega)).trans (mem i hi)⟩
  unfold maskedTime splitTime
  omega

end MatrixAlgorithms.Tournament
