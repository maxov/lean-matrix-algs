import Algorithms.Matrix.Vector.Kernel
import Algorithms.Machine.Memory.Scratch

/-! Divide the square of each entry by a scaled second vector. Division
is total, including when either denominator factor vanishes. -/
noncomputable section
namespace MatrixAlgorithms.Kernel
open RAMLib RAMLib.Algebraic Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n w p q r : ℕ} {s : D} {x y : Vec n} {c : ℝ}

def squareRatio : Block :=
  .seq (.op (.alu .mul 8 ![8,8])) <| .seq (.op (.alu .mul 8 ![8,7])) (checkedDiv 8 9 10)

def squareRatios (src : Reg) := update (.seq (pair src) squareRatio)

theorem squareRatios_spec {src : Reg} (head : Bounds s n) (left : s.regs src = .inl p)
    (right : s.regs 5 = .inl q) (dest : s.regs 4 = .inl r) (live : Protected src)
    (inv : s.regs 7 = .inr c⁻¹)
    (room : r+n ≤ 2^w) (fit : n < 2^w) (hp : p+n ≤ 2^w) (hq : q+n ≤ 2^w)
    (sx : p+n ≤ r ∨ r ≤ p) (sy : q+n ≤ r ∨ r ≤ q)
    (hx : Holds s p x) (hy : Holds s q y) :
    ∃ t, Exec w (squareRatios src) s t (1+(n*15+2)) ∧
      Writes w (squareRatios src) s r n ∧
      Holds t r (fun i => (x i)^2 / (c*y i)) ∧ Keep s t ∧ Outside s t r n := by
  apply zipWith_spec (f := fun u v => u^2/(c*v)) (op := squareRatio) (b := 6)
    rfl _ head left right dest live room fit hp hq sx sy hx hy
  intro d u v keep a b
  have sq := exec_mul (w := w) (dst := 8) a a
  have prod := exec_mul (s := d.set 8 (.inr (u*u))) (w := w) (dst := 8) (a := 8) (b := 7)
    (x := u*u) (y := c⁻¹) rfl (by exact (keep 7 (by decide)).trans inv)
  obtain ⟨e,div,val,_,_⟩ := checkedDiv_spec (s := (d.set 8 (.inr (u*u))).set 8 (.inr (u*u*c⁻¹)))
    (a := 8) (b := 9) (flag := 10) (x := u*u*c⁻¹) (y := v) w rfl b (by decide) (by decide)
  have run := sq.seq (prod.seq div)
  refine ⟨_,run,?_,Frame.scratch run.within {8,10} (by rfl)⟩
  rw [val,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev,pow_two]
  congr 1
  ring

end MatrixAlgorithms.Kernel
