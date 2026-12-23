module
public import Algorithms.Machine.Parameters.Compose
public import Algorithms.Machine.Algebraic.Scan

/-! Polynomially bounded address arithmetic. The subtraction routine
implements truncated subtraction even when the hardware would fault. -/
@[expose] public section
noncomputable section
namespace RAMLib.Parameters.Word
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic Growth
variable {α : Type} {p : ℕ} {E : Context α p} {f g : α → ℕ}

theorem add (a : Word E f) (b : Word E g) : Word E (fun x => f x + g x) := by
  have h := a.poly.add b.poly
  refine ⟨h,a.eval.short b.eval h fun i j => ⟨.op (.alu .wordAdd i ![i,j]),?_⟩⟩
  intro x w fit s hi hj
  exact (exec_wordAdd hi hj fit).within.mono (by decide)

theorem mul (a : Word E f) (b : Word E g) : Word E (fun x => f x * g x) := by
  have h := a.poly.mul b.poly
  refine ⟨h,a.eval.short b.eval ((a.poly.max b.poly).max h)
    fun i j => ⟨.op (.alu .wordMul i ![i,j]),?_⟩⟩
  intro x w fit s hi hj
  obtain ⟨fab,fc⟩ := max_lt_iff.mp fit
  obtain ⟨fa,fb⟩ := max_lt_iff.mp fab
  exact (exec_wordMul hi hj fa fb fc).within.mono (by decide)

theorem succ (a : Word E f) : Word E (fun x => (f x).succ) := a.add (const 1)

theorem pow (k : ℕ) (a : Word E f) : Word E (fun x => f x ^ k) := by
  induction k with
  | zero => simpa using (const (E := E) 1)
  | succ k ih => simp only [Nat.pow_succ]; exact ih.mul a

theorem sub (a : Word E f) (b : Word E g) : Word E (fun x => f x - g x) := by
  refine ⟨a.poly.mono (fun _ => Nat.sub_le ..),a.eval.short b.eval (a.poly.max b.poly)
    fun i j => ⟨.branch (belowLength i j) (.op (.const i (.word 0)))
      (.op (.alu .wordSub i ![i,j])),?_⟩⟩
  intro x w fit s hi hj
  obtain ⟨fa,fb⟩ := max_lt_iff.mp fit
  have test := wordLt_eval fa fb hi hj
  by_cases lt : f x < g x
  · rw [Nat.sub_eq_zero_of_le lt.le]
    exact ⟨2,by decide,.branch_pos (n := 1) (test.trans (by simp [lt]))
      (exec_word (Nat.two_pow_pos _))⟩
  exact ⟨3,by decide,.branch_neg (n := 1) (test.trans (by simp [lt]))
    (exec_wordSub hi hj fa (le_of_not_gt lt))⟩

theorem max (a : Word E f) (b : Word E g) : Word E (fun x => Max.max (f x) (g x)) := by
  have eq : (fun x => Max.max (f x) (g x)) = fun x => f x + (g x - f x) :=
    funext fun _ => by omega
  rw [eq]
  exact a.add (b.sub a)

theorem min (a : Word E f) (b : Word E g) : Word E (fun x => Min.min (f x) (g x)) := by
  have eq : (fun x => Min.min (f x) (g x)) = fun x => f x - (f x - g x) :=
    funext fun _ => by omega
  rw [eq]
  exact a.sub (a.sub b)

theorem div (a : Word E f) (b : Word E g) (pos : ∀ x, 0 < g x) :
    Word E (fun x => f x / g x) := by
  refine ⟨a.poly.mono (fun _ => Nat.div_le_self ..),a.eval.short b.eval (a.poly.max b.poly)
    fun i j => ⟨.op (.alu .wordDiv i ![i,j]),?_⟩⟩
  intro x w fit s hi hj
  obtain ⟨fa,fb⟩ := max_lt_iff.mp fit
  exact (exec_wordDiv hi hj fa fb (pos x)).within.mono (by decide)

end RAMLib.Parameters.Word
