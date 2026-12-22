import Algorithms.Discrepancy.Gaussian.Theory.Exact
import Algorithms.Matrix.Rational.Product
import Algorithms.Machine.Algebraic.Tabulate
import Algorithms.Machine.Memory.Scratch

/-! Work with two rational registers per complex number on Frontier.
All signs and zero tests are exact. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

abbrev Q := ordered ℚ
abbrev X := Data Q 48
abbrev Prog := Code Q 48

variable {n m w p q r u b i j k lo hi : ℕ} {s a t : X}
    {x y z : G} {A : Table n} {B : Table (n+1)} {c : Fin (n+1)}

def Pair (s : X) (l h : Fin 48) (x : G) : Prop :=
  s.regs l = .inr x.1 ∧ s.regs h = .inr x.2

theorem Pair.keep {R : Set (Fin 48)} {l h : Fin 48} (v : Pair s l h x)
    (f : Frame R ∅ s t) (hl : l ∉ R) (hh : h ∉ R) : Pair t l h x :=
  ⟨(f.reg _ hl).trans v.1,(f.reg _ hh).trans v.2⟩

def multiply : Prog :=
  .seq (.op (.alu .mul 12 ![8,10])) <| .seq (.op (.alu .mul 13 ![9,11])) <|
  .seq (.op (.alu .mul 16 ![8,11])) <| .seq (.op (.alu .mul 17 ![9,10])) <|
  .seq (.op (.alu .sub 8 ![12,13])) (.op (.alu .add 9 ![16,17]))

theorem multiply_spec (w : ℕ) (hx : Pair s 8 9 x) (hy : Pair s 10 11 y) :
    ∃ t, Exec w multiply s t 6 ∧ Pair t 8 9 (mul x y) ∧ Frame {8,9,12,13,16,17} ∅ s t := by
  have aux : ∃ t, Exec w multiply s t 6 ∧ Pair t 8 9 (mul x y) :=
    ⟨_,thenDo 5 (exec_mul hx.1 hy.1) <|
       thenDo 4 (exec_mul (x := x.2) (y := y.2) (by exact hx.2) (by exact hy.2)) <|
       thenDo 3 (exec_mul (x := x.1) (y := y.2) (by exact hx.1) (by exact hy.2)) <|
       thenDo 2 (exec_mul (x := x.2) (y := y.1) (by exact hx.2) (by exact hy.1)) <|
       thenDo 1 (exec_sub (x := x.1*y.1) (y := x.2*y.2) rfl rfl)
         (exec_add (x := x.1*y.2) (y := x.2*y.1) rfl rfl),rfl,rfl⟩
  obtain ⟨_,run,out⟩ := aux
  exact ⟨_,run,out,Frame.scratch run.within _ (by decide)⟩

def sq (x : G) := x.1*x.1+x.2*x.2

theorem sq_pos : 0 < sq x ↔ x ≠ (0,0) := by
  have le : 0 ≤ sq x := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  rw [lt_iff_le_and_ne, and_iff_right le, ne_comm]
  simp [sq,add_eq_zero_iff_of_nonneg (mul_self_nonneg x.1) (mul_self_nonneg x.2), Prod.ext_iff]

def normSq (l h : Fin 48) : Prog :=
  .seq (.op (.alu .mul 12 ![l,l])) <| .seq (.op (.alu .mul 13 ![h,h]))
    (.op (.alu .add 12 ![12,13]))

theorem normSq_spec {l h : Fin 48} (w : ℕ) (v : Pair s l h x) (ok : h ≠ 12) :
    ∃ t, Exec w (normSq l h) s t 3 ∧ t.regs 12 = .inr (sq x) ∧ Frame {12,13} ∅ s t := by
  have aux : ∃ t, Exec w (normSq l h) s t 3 ∧ t.regs 12 = .inr (sq x) :=
    ⟨_,thenDo 2 (exec_mul v.1 v.1) <|
      thenDo 1 (exec_mul (x := x.2) (y := x.2) (by simp [Data.set,ok,v.2]) (by simp [Data.set,ok,v.2]))
        (exec_add (x := x.1*x.1) (y := x.2*x.2) rfl rfl),rfl⟩
  obtain ⟨_,run,out⟩ := aux
  exact ⟨_,run,out,Frame.scratch run.within _ rfl⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM
