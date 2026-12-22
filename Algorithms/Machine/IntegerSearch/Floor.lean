module

public import Algorithms.Machine.IntegerSearch.Rounded
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-! Signed floor by two natural ceiling searches. The first finds a
nonnegative integer above x. Subtract the ceiling of the remaining gap.
All integer magnitudes are stored as field elements. -/
@[expose] public section
namespace RAMLib.Algebraic.IntegerSearch
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
    {r w n : ℕ} {s : Data (ordered K) r} {u : Fin 7 ↪ Fin r} {x : K} {tmp : Fin r}

theorem floor_eq (x : K) :
    (⌈x⌉₊ : K) - (⌈(⌈x⌉₊ : K)-x⌉₊ : K) = (⌊x⌋ : K) := by
  have up := Nat.le_ceil x
  have down := Nat.le_ceil ((⌈x⌉₊ : K)-x)
  have lt := Nat.ceil_lt_add_one (sub_nonneg.mpr up)
  have eq : ⌊x⌋ = (⌈x⌉₊ : ℤ) - (⌈(⌈x⌉₊ : K)-x⌉₊ : ℤ) := by
    apply Int.floor_eq_iff.mpr
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
    constructor <;> linarith
  rw [eq,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]

theorem ceil_bounds (h : |x| ≤ n) : ⌈x⌉₊ ≤ n+1 ∧ ⌈(⌈x⌉₊ : K)-x⌉₊ ≤ n+1 := by
  obtain ⟨l,r⟩ := abs_le.mp h
  refine ⟨(Nat.ceil_le.mpr r).trans (Nat.le_succ _),Nat.ceil_le.mpr ?_⟩
  rw [Nat.cast_add,Nat.cast_one]
  rcases le_total 0 x with pos|neg
  · linarith [Nat.ceil_lt_add_one pos,show (0:K) ≤ n from Nat.cast_nonneg n]
  · rw [Nat.ceil_eq_zero.mpr neg,Nat.cast_zero]
    linarith

def floor (u : Fin 7 ↪ Fin r) (tmp : Fin r) : Code (ordered K) r :=
  .seq (ceil u) <| .seq (.op (.copy tmp (u 3))) <| .seq (.op (.alu .sub (u 0) ![u 3,u 0])) <|
    .seq (ceil u) (.op (.alu .sub (u 3) ![tmp,u 3]))

def floorCost (n : ℕ) := 2*(11*Nat.clog 2 (n+1)+11)+3

theorem floor_spec (w : ℕ) (safe : ∀ i, tmp ≠ u i)
    (arg : s.regs (u 0) = .inr x) (bound : |x| ≤ n) :
    ∃ t, ExecWithin w (floor u tmp) s t (floorCost n) ∧ t.regs (u 3) = .inr (⌊x⌋ : K) := by
  obtain ⟨a,first,z⟩ := ceil_spec w arg
  have orig := ((ceil_frame first.within).reg (u 0) (by simp)).trans arg
  let b := a.set tmp (.inr (⌈x⌉₊ : K))
  have save : Exec w (.op (.copy tmp (u 3))) a b 1 := by
    apply Cslib.Program.Exec.op
    change (Op.copy (M := ordered K) tmp (u 3)).eval w a = _
    simp [Op.eval,Data.move,z,admissible,b]
  have sub := exec_sub (w := w) (s := b) (dst := u 0) (a := u 3) (b := u 0)
    (x := (⌈x⌉₊ : K)) (y := x) (by simp [b,Data.set,(safe 3).symm,z])
      (by simp [b,Data.set,(safe 0).symm,orig])
  obtain ⟨c,second,y⟩ := ceil_spec w (u := u)
    (s := b.set (u 0) (.inr ((⌈x⌉₊ : K)-x))) (x := (⌈x⌉₊ : K)-x) (by simp [Data.set])
  have top : c.regs tmp = .inr (⌈x⌉₊ : K) := by
    rw [(ceil_frame second.within).reg _ (by simp [safe])]
    simp [Data.set,b,safe]
  have diff := exec_sub (dst := u 3) (w := w) top y
  rw [floor_eq] at diff
  refine ⟨_,(first.seq (save.seq (sub.seq (second.seq diff)))).within.mono ?_,by simp [Data.set]⟩
  obtain ⟨l,r⟩ := ceil_bounds bound
  have := Nat.clog_mono_right 2 l
  have := Nat.clog_mono_right 2 r
  unfold floorCost ceilCost
  split_ifs <;> omega

end RAMLib.Algebraic.IntegerSearch
