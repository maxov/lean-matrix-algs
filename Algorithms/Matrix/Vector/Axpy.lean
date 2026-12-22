import Algorithms.Matrix.Vector.Kernel

/-! In-place x ← x + ηy. Register 15 holds the rate for the whole loop. -/
namespace MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

def axpy : Block :=
  update (.seq (pair 4) (.seq (.op (.alu .mul 10 ![15,9])) (.op (.alu .add 8 ![8,10]))))

theorem axpy_spec {n w p q : ℕ} {s : D} {x y : Vec n} {η : ℝ}
    (head : Bounds s n) (left : s.regs 4 = .inl p) (right : s.regs 5 = .inl q)
    (rate : s.regs 15 = .inr η) (fit : n < 2^w) (hp : p+n ≤ 2^w) (hq : q+n ≤ 2^w)
    (safe : q+n ≤ p ∨ p ≤ q) (hx : Holds s p x) (hy : Holds s q y) :
    ∃ t, Exec w axpy s t (1+(n*11+2)) ∧ Writes w axpy s p n ∧
      Holds t p (x+η • y) ∧ Keep s t ∧ Outside s t p n := by
  refine zipWith_spec (b := 2) (f := fun u v => u+η*v)
    (op := .seq (.op (.alu .mul 10 ![15,9])) (.op (.alu .add 8 ![8,10])))
    rfl ?_ head left right left (by decide) hp fit hp hq (by omega) safe hx hy
  intro d u v k hu hv
  have mul := exec_mul (w := w) (dst := 10) ((k 15 (by decide)).trans rate) hv
  refine ⟨_,mul.seq (exec_add (dst := 8) (a := 8) (b := 10) (x := u) (y := η*v)
    (by exact hu) rfl),rfl,⟨?_,fun _ _ => rfl⟩⟩
  intro i hi
  simp at hi
  simp [Data.set,hi]

end
end MatrixAlgorithms.Kernel
