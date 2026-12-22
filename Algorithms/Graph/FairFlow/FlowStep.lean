import Algorithms.Machine.Algebraic.AddressPair
import Algorithms.Matrix.Indexed.Kernel

/-! Restrict a signed arc to the two surviving endpoints and write
its original forest slot and both leaf addresses to registers. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms Kernel RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {w n p q a i k z r b j : ℕ} {s : D} {d x y u : ℝ}

def flowValue (d x y u : ℝ) := u*d*(1-x)*(1-y)

def flowStep : Block :=
  .seq (addressPair 13 14 5 18 3 1) <| .seq (loadAt 12 16 7 3) <|
  .seq (loadAt 15 16 6 13) <| .seq (loadAt 16 16 6 14) <|
  .seq (.op (.alu .sub 15 ![8,15])) <| .seq (.op (.alu .sub 16 ![8,16])) <|
  .seq (.op (.alu .mul 12 ![20,12])) <| .seq (.op (.alu .mul 12 ![12,15])) <|
  .seq (.op (.alu .mul 12 ![12,16])) <|
  .seq (wordAddress 13 9 10 13) <| .seq (wordAddress 14 9 10 14) <|
  .seq (wordAddress 19 17 18 3) (.op (.alu .wordAdd 3 ![3,1]))

theorem flowStep_spec (cur : s.regs 3 = .inl i) (one : s.regs 1 = .inl 1)
    (unit : s.regs 8 = .inr 1) (first : s.regs 9 = .inl a) (stride : s.regs 10 = .inl 2)
    (flow : s.regs 7 = .inl p) (cut : s.regs 6 = .inl q) (arcs : s.regs 5 = .inl r)
    (node : s.regs 17 = .inl b) (three : s.regs 18 = .inl 3) (scale : s.regs 20 = .inr u)
    (left : s.mem (r+3*i) = .inl j) (right : s.mem (r+3*i+1) = .inl k)
    (md : s.mem (p+i) = .inr d) (mx : s.mem (q+j) = .inr x) (my : s.mem (q+k) = .inr y)
    (fd : p+i < 2^w) (fx : q+j < 2^w) (fy : q+k < 2^w) (fits : r+3*i+1 < 2^w)
    (wide : 3 < 2^w) (fa : a+2*j < 2^w) (fb : a+2*k < 2^w) (fn : b+3*i < 2^w) :
    ∃ t, ExecWithin w flowStep s t 23 ∧ t.regs 3 = .inl (i+1) ∧ t.mem = s.mem ∧
      t.regs 19 = .inl (b+3*i) ∧ t.regs 13 = .inl (a+2*j) ∧ t.regs 14 = .inl (a+2*k) ∧
      t.regs 12 = .inr (flowValue d x y u) := by
  unfold flowStep
  refine ⟨_,⟨23,le_rfl,thenDo 18 (exec_addressPair arcs three cur one
    (by decide) (by decide) (by decide) (by decide) wide (by omega) fits
    (by omega : j < 2^w) (by omega : k < 2^w) left right) <|
    thenDo 16 (exec_loadFieldAt (a := p) (i := i) flow cur fd md) <|
    thenDo 14 (exec_loadFieldAt (a := q) (i := j) cut rfl fx mx) <|
    thenDo 12 (exec_loadFieldAt (a := q) (i := k) cut rfl fy my) <|
    thenDo 11 (exec_sub (x := 1) (y := x) unit rfl) <|
    thenDo 10 (exec_sub (x := 1) (y := y) unit rfl) <|
    thenDo 9 (exec_mul (x := u) (y := d) scale rfl) <|
    thenDo 8 (exec_mul (x := u*d) (y := 1-x) rfl rfl) <|
    thenDo 7 (exec_mul (x := u*d*(1-x)) (y := 1-y) rfl rfl) <|
    thenDo 5 (exec_wordAddress (p := a) (d := 2) (i := j) first stride rfl
      (by decide) (by omega) (by omega) fa) <|
    thenDo 3 (exec_wordAddress (p := a) (d := 2) (i := k) first stride rfl
      (by decide) (by omega) (by omega) fb) <|
    thenDo 1 (exec_wordAddress (p := b) (d := 3) (i := i) node three cur
      (by decide) wide (by omega) fn)
      (exec_wordAdd (u := i) (v := 1) cur one (by omega))⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

end GraphAlgorithms.Congestion.Network.Regional
