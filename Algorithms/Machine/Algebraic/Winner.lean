module
public import Algorithms.Machine.Algebraic.Arithmetic
public import Algorithms.Machine.Algebraic.Order
public import Algorithms.Foundations.Sequence.Minimum

/-! Select the lesser field value and its word payload, breaking ties
to the left. The two branches take the same number of instructions. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence

variable {r w : ℕ} {s : Data real r} {a b c d k v : Fin r} {x y : ℕ × ℝ}

theorem exec_realCopy {u : ℝ} (h : s.regs a = .inr u) :
    Exec w (.op (.copy b a)) s (s.set b (.inr u)) 1 := by
  apply Cslib.Program.Exec.op
  change (Op.copy (M := real) b a).eval w s = _
  simp [Op.eval,real,model,Data.move,h,admissible]

def winner (k v a b c d : Fin r) : Code real r :=
  .branch (.test .lt ![d,b])
    (.seq (.op (.copy k c)) (.seq (.op (.copy v d)) (.op (.copy v v))))
    (.seq (.op (.copy k a)) (.op (.copy v b)))

def selected (s : Data real r) (k v : Fin r) (z : ℕ × ℝ) :=
  (s.set k (.inl z.1)).set v (.inr z.2)

theorem winner_spec (ka : s.regs a = .inl x.1) (va : s.regs b = .inr x.2)
    (kc : s.regs c = .inl y.1) (vc : s.regs d = .inr y.2)
    (hb : b ≠ k) (hd : d ≠ k) (fx : x.1 < 2^w) (fy : y.1 < 2^w) :
    Exec w (winner k v a b c d) s (selected s k v (lower x y)) 4 := by
  have cond := lt_eval w vc va
  unfold lower
  split
  next le =>
    apply Cslib.Program.Exec.branch_neg (n := 2)
    · exact cond.trans (by simp [not_lt.mpr le])
    exact (exec_copy ka fx).seq (exec_realCopy (by simp [Data.set,hb,va]))
  next h =>
    apply Cslib.Program.Exec.branch_pos (n := 3)
    · exact cond.trans (by simp [lt_of_not_ge h])
    have id : (selected s k v y).set v (.inr y.2) = selected s k v y := by
      simp [selected,Data.set]
    have move := exec_realCopy (w := w) (a := v) (b := v) (s := selected s k v y)
      (u := y.2) (by simp [selected,Data.set])
    rw [id] at move
    exact (exec_copy kc fy).seq ((exec_realCopy (by simp [Data.set,hd,vc])).seq move)

end RAMLib.Algebraic
