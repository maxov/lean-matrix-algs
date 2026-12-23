module
public import Algorithms.Machine.Parameters.Compose
public import Algorithms.Machine.Algebraic.Equality

/-! Compute size-dependent rational literals using ordinary field
instructions. Guard inversion so the result also agrees with Lean at zero. -/
@[expose] public section
noncomputable section
namespace RAMLib.Parameters
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic Growth
variable {α : Type} {p : ℕ} {E : Context α p} {f g : α → ℚ}

theorem Word.cast {n : α → ℕ} (a : Word E n) : Field E (fun x => n x) := by
  unfold Field
  refine a.eval.short (Word.const 0).eval a.poly fun i _ => ⟨.op (.alu .toField i ![i]),?_⟩
  intro x w fit s hi _
  rw [Rat.cast_natCast]
  exact (exec_toField hi fit).within.mono (by decide)

namespace Field

theorem add (a : Field E f) (b : Field E g) : Field E (fun x => f x + g x) := by
  unfold Field at *
  refine a.short b (Polynomial.const 0) fun i j => ⟨.op (.alu .add i ![i,j]),?_⟩
  intro x w _ s hi hj
  rw [Rat.cast_add]
  exact (exec_add hi hj).within.mono (by decide)

theorem sub (a : Field E f) (b : Field E g) : Field E (fun x => f x - g x) := by
  unfold Field at *
  refine a.short b (Polynomial.const 0) fun i j => ⟨.op (.alu .sub i ![i,j]),?_⟩
  intro x w _ s hi hj
  rw [Rat.cast_sub]
  exact (exec_sub hi hj).within.mono (by decide)

theorem neg (a : Field E f) : Field E (fun x => -(f x)) := by
  simpa only [zero_sub] using (const 0).sub a

theorem mul (a : Field E f) (b : Field E g) : Field E (fun x => f x * g x) := by
  unfold Field at *
  refine a.short b (Polynomial.const 0) fun i j => ⟨.op (.alu .mul i ![i,j]),?_⟩
  intro x w _ s hi hj
  rw [Rat.cast_mul]
  exact (exec_mul hi hj).within.mono (by decide)

theorem pow (k : ℕ) (a : Field E f) : Field E (fun x => f x ^ k) := by
  induction k with
  | zero => simpa using (const (E := E) 1)
  | succ k ih => simp only [pow_succ]; exact ih.mul a

theorem inv (a : Field E f) : Field E (fun x => (f x)⁻¹) := by
  have b := const (E := E) 0
  unfold Field at *
  apply a.binary b 4
  intro r d room
  let i : Fin r := ⟨d,by omega⟩
  let j : Fin r := ⟨d+1,by omega⟩
  refine ⟨.branch (.test .eq ![i,j]) .skip
    (.seq (.op (.const j (.rational 1))) (.op (.alu .div i ![j,i]))),?_⟩
  intro x w _ s hi hj
  rw [Rat.cast_zero] at hj
  rw [Rat.cast_inv]
  have test := eq_eval w hi hj
  by_cases zero : (f x : ℝ) = 0
  · exact ⟨s,⟨1,one_le_time,.branch_pos (n := 0) (test.trans (by simp [zero])) .skip⟩,
      by simp [hi,zero], Keeps.refl ..⟩
  have ne : i ≠ j := by simp [i,j]
  have keep : (s.set j (.inr 1)).regs i = .inr (f x : ℝ) := by
    rw [Data.set]; simp [ne]; exact hi
  have run := (exec_one (s := s) (dst := j) (w := w)).seq
    (exec_div (dst := i) (a := j) (x := 1) (by simp [Data.set]) keep zero)
  exact ⟨_,⟨4,const_le_time le_rfl,.branch_neg (n := 2) (test.trans (by simp [zero])) run⟩,
    by simp [Data.set,i,one_div],
    ((Keeps.set s j _).mono (Nat.le_succ _)).trans (Keeps.set _ i _)⟩

theorem div (a : Field E f) (b : Field E g) : Field E (fun x => f x / g x) := by
  simp only [div_eq_mul_inv]
  exact a.mul b.inv

end Field
end RAMLib.Parameters
