import Applications.Discrepancy.Gaussian.Determinant.Arithmetic

/-! Multiply by the conjugate divided by the squared magnitude.
Only the nonzero-pivot branch calls this routine. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k lo hi : ℕ} {s a t : X}
    {x y z : G} {A : Table n} {B : Table (n+1)} {c : Fin (n+1)}

theorem move {dst src : Fin 48} {f : ℚ} (h : s.regs src = .inr f) :
    Exec w (.op (.copy dst src)) s (s.set dst (.inr f)) 1 := by
  apply Cslib.Program.Exec.op
  change (Op.copy (M := Q) dst src).eval w s = _
  simp [Op.eval,Data.move,h,admissible]

def inversePair (y : G) : G := (y.1/sq y,-(y.2/sq y))

theorem mul_inversePair (x y : G) : mul x (inversePair y) = div x y := by
  apply Prod.ext <;> simp [mul,inversePair,Exact.div,sq,div_eq_mul_inv] <;> ring

def reciprocal : Prog :=
  .seq (normSq 18 19) <| .seq (.op (.alu .div 10 ![18,12])) <|
  .seq (.op (.alu .div 11 ![19,12])) (.op (.alu .neg 11 ![11]))

theorem reciprocal_spec (w : ℕ) (v : Pair s 18 19 y) (ne : y ≠ (0,0)) :
    ∃ t, Exec w reciprocal s t 6 ∧ Pair t 10 11 (inversePair y) ∧ Frame {10,11,12,13} ∅ s t := by
  have nz := (sq_pos.mpr ne).ne'
  obtain ⟨a,run,d,f⟩ := normSq_spec w v (by decide)
  have u := v.keep f (by decide) (by decide)
  have aux : ∃ t, Exec w reciprocal s t 6 ∧ Pair t 10 11 (inversePair y) :=
    ⟨_,thenDo 3 run <| thenDo 2 (exec_div u.1 d nz) <|
      thenDo 1 (exec_div (x := y.2) (y := sq y) (by exact u.2) (by exact d) nz)
        (exec_neg (x := y.2/sq y) rfl),rfl,rfl⟩
  obtain ⟨t,go,out⟩ := aux
  exact ⟨_,go,out,Frame.scratch go.within _ (by decide)⟩

def quotient : Prog := .seq reciprocal multiply

theorem quotient_spec (w : ℕ) (hx : Pair s 8 9 x) (hy : Pair s 18 19 y) (ne : y ≠ (0,0)) :
    ∃ t, Exec w quotient s t 12 ∧ Pair t 8 9 (div x y) ∧ Frame {8,9,10,11,12,13,16,17} ∅ s t := by
  obtain ⟨a,inv,u,f⟩ := reciprocal_spec w hy ne
  obtain ⟨t,run,out,_⟩ := multiply_spec w (hx.keep f (by decide) (by decide)) u
  have e : Exec w quotient s t 12 := inv.seq run
  rw [mul_inversePair] at out
  exact ⟨_,e,out,Frame.scratch e.within _ (by decide)⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM
