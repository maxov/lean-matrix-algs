import Algorithms.Matrix.Indexed.Kernel
import Algorithms.Machine.Algebraic.Literal
import Algorithms.Machine.Memory.Protected

/-! Evaluate both masked balance columns from the active flag,
the cut, the split side and the root weight. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms Kernel RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {w n p q a i k z r : ℕ} {s : D} {d x y u : ℝ}

def balanceValue (supply : Bool) (d cut side active : ℝ) :=
  d * (1-cut) * active * (if supply then side else 1-side) *
    (if supply then 1/24 else 1)

def balanceCalc (supply : Bool) : Block :=
  .seq (.op (.alu .sub 13 ![8,13])) <| .seq (.op (.alu .mul 12 ![12,13])) <|
  .seq (.op (.alu .mul 12 ![12,15])) <|
  .seq (if supply then .skip else .op (.alu .sub 14 ![8,14])) <|
  .seq (.op (.alu .mul 12 ![12,14])) <|
  .seq (.op (.const 16 (.rational (if supply then 1/24 else 1)))) (.op (.alu .mul 12 ![12,16]))

theorem balanceCalc_spec (supply : Bool) (one : s.regs 8 = .inr 1)
    (mass : s.regs 12 = .inr d) (cut : s.regs 13 = .inr x)
    (side : s.regs 14 = .inr y) (act : s.regs 15 = .inr u) :
    ∃ t, ExecWithin w (balanceCalc supply) s t 7 ∧
      t.regs 12 = .inr (balanceValue supply d x y u) ∧ t.mem = s.mem := by
  let v := ((s.set 13 (.inr (1-x))).set 12 (.inr (d*(1-x)))).set 12 (.inr (d*(1-x)*u))
  have sub := exec_sub (w := w) (dst := 13) one cut
  have mask := exec_mul (w := w) (s := s.set 13 (.inr (1-x))) (dst := 12)
    (a := 12) (b := 13) (x := d) (y := 1-x) mass rfl
  have rest := exec_mul (w := w) (s := (s.set 13 (.inr (1-x))).set 12 (.inr (d*(1-x))))
    (dst := 12) (a := 12) (b := 15) (x := d*(1-x)) (y := u) rfl act
  let c := if supply then y else 1-y
  let t := if supply then v else v.set 14 (.inr (1-y))
  have branch : ExecWithin (M := real) w (if supply then .skip else .op (.alu .sub 14 ![8,14])) v t 1 := by
    cases supply
    · exact (exec_sub (s := v) (a := 8) (b := 14) (dst := 14) (w := w) (x := 1) (y := y) one side).within
    exact ⟨0,by decide,.skip⟩
  let m := d*(1-x)*u
  let b : ℚ := if supply then 1/24 else 1
  have scale := exec_mul (s := t) (w := w) (dst := 12) (a := 12) (b := 14)
    (x := m) (y := c) (by cases supply <;> rfl) (by cases supply <;> first | rfl | exact side)
  have factor := exec_rational (s := t.set 12 (.inr (m*c))) (dst := 16) w b
  have mul := exec_mul (s := (t.set 12 (.inr (m*c))).set 16 (.inr b))
    (w := w) (dst := 12) (a := 12) (b := 16) (x := m*c) (y := b) rfl rfl
  refine ⟨_,sub.within.seq (mask.within.seq (rest.within.seq (branch.seq
    (scale.within.seq (factor.within.seq mul.within))))),?_,?_⟩
  · change Sum.inr (m*c*(b:ℝ)) = _
    cases supply <;> simp [balanceValue,m,c,b]
  cases supply <;> rfl

end GraphAlgorithms.Congestion.Network.Regional
