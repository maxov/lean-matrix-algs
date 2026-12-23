import Algorithms.Solvers.Preconditioning.Step
import Algorithms.Matrix.Vector.Dot
import Computation.Algebraic.Winner

/-!
# Vector operations for conjugate gradient

A vector update scales either the first or second operand and overwrites
the first. The coefficient stays available for a second call. A quotient
tests the divisor before division to support both startup and convergence.
-/
noncomputable section
namespace MatrixAlgorithms.ConjugateGradient.RAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel Operator

variable {n w p q : ℕ} {s : D} {dst src : Reg} {x y : Vec n} {a b : ℝ}

def quotient (num den : Reg) : Block :=
  .seq (.op (.copy 6 num)) (checkedDiv 6 den 7)

theorem quotient_spec (num : s.regs src = .inr a) (den : s.regs dst = .inr b)
    (d6 : dst ≠ 6) (d7 : dst ≠ 7) :
    ∃ t, Exec w (quotient src dst) s t 5 ∧ t.regs 6 = .inr (a / b) ∧
      Preserves s t ∧ t.regs 11 = s.regs 11 ∧ t.mem = s.mem := by
  have mov := exec_realCopy (w := w) (b := 6) num
  obtain ⟨t,run,value,_,fr⟩ := checkedDiv_spec (s := s.set 6 (.inr a)) (a := 6)
    (b := dst) (flag := 7) (x := a) (y := b) w rfl (by simp [Data.set,d6,den]) (by decide) d7
  have ex := mov.seq run
  exact ⟨_,ex,value,preserves ex.within rfl,fr.reg 11 (by decide),fr.mem_eq⟩

def inner (left right : Reg) : Block := .seq (point 14 right left) dot

theorem inner_spec (head : Header s n) (left : s.regs dst = .inl p) (right : s.regs src = .inl q)
    (ls : Live dst) (rs : Live src) (hp : p+n < 2^w) (hq : q+n < 2^w)
    (hx : Holds s p x) (hy : Holds s q y) :
    ∃ t, ExecWithin w (inner dst src) s t (9*n+7) ∧ t.regs 11 = .inr (dotProduct x y) ∧
      Preserves s t ∧ t.mem = s.mem := by
  obtain ⟨u,start,bounds,r,l,k,mem⟩ := point_spec head head.rows right left rs ls
    (by omega : n < 2^w) (by omega) (by omega)
  obtain ⟨t,run,value,keep,rest⟩ := dot_spec bounds l r (by omega : n < 2^w) hp.le hq.le
    (x := x) (y := y) (fun i => (congrFun mem _).trans (hx i))
    (fun i => (congrFun mem _).trans (hy i))
  exact ⟨_,(start.within.seq run).mono (by omega),value,k.trans (of_keep keep),rest.trans mem⟩

def scaled (left : Bool) : Block :=
  .seq (.op (.alu .mul 10 ![6,if left then 8 else 9]))
    (.op (.alu .add 8 ![if left then 9 else 8,10]))

def combine (swap : Bool) (dst src : Reg) : Block :=
  .seq (point 14 src dst) (update (.seq (pair 4) (scaled swap)))

theorem combine_spec (swap : Bool) (head : Header s n)
    (left : s.regs dst = .inl p) (right : s.regs src = .inl q) (scalar : s.regs 6 = .inr a)
    (ls : Live dst) (rs : Live src) (hp : p+n < 2^w) (hq : q+n < 2^w)
    (safe : p ≤ q) (hx : Holds s p x) (hy : Holds s q y) :
    ∃ t, ExecWithin w (combine swap dst src) s t (11*n+6) ∧
      Holds t p (if swap then y + a • x else x + a • y) ∧
      Preserves s t ∧ t.regs 6 = .inr a ∧ Outside s t p n := by
  obtain ⟨u,start,bounds,r,l,k,mem⟩ := point_spec head head.rows right left rs ls
    (by omega : n < 2^w) (by omega) (by omega)
  have coeff := (Frame.saved start.within 6 rfl).trans scalar
  let f := fun m v : ℝ => (if swap then v else m) + a * (if swap then m else v)
  have op (d : D) (m v : ℝ) (keep : Keep u d) (hm : d.regs 8 = .inr m)
      (hv : d.regs 9 = .inr v) :
      ∃ e, Exec w (scaled swap) d e 2 ∧ e.regs 8 = .inr (f m v) ∧ Frame {8,10} ∅ d e := by
    have fst : d.regs (if swap then 8 else 9) = .inr (if swap then m else v) := by
      cases swap <;> assumption
    have snd : (d.set 10 (.inr (a * (if swap then m else v)))).regs
        (if swap then 9 else 8) = .inr (if swap then v else m) := by
      cases swap <;> assumption
    have mul := exec_mul (w := w) (dst := 10) ((keep 6 (by decide)).trans coeff) fst
    have add := exec_add (w := w) (dst := 8) (b := 10) (y := a * (if swap then m else v)) snd rfl
    exact ⟨_,mul.seq add,rfl,Frame.scratch (mul.seq add).within _ rfl⟩
  obtain ⟨t,run,_,out,keep,rest⟩ := zipWith_spec (x := x) (y := y) (b := 2) (op := scaled swap)
    (f := f) rfl op bounds l r l (by decide) hp.le (by omega) hp.le hq.le (by omega)
    (.inr safe) (fun i => (congrFun mem _).trans (hx i)) (fun i => (congrFun mem _).trans (hy i))
  refine ⟨_,(start.seq run).within.mono (by omega),?_,k.trans (of_keep keep),
    (keep 6 (by decide)).trans coeff,fun j hj => (rest _ hj).trans (congrFun mem _)⟩
  cases swap <;> exact out

end MatrixAlgorithms.ConjugateGradient.RAM
