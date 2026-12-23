import Applications.Cut.Uniform.Rounding.Scales
import Algorithms.Matrix.Vector.SquareRatio

/-! Read the price vector pointer and the incumbent score returned by
the initial scan. Compute the two field factors used for the rate matrix. -/
noncomputable section
namespace UniformCut.RAM.Assembly
open MatrixAlgorithms RealCut RAMLib RAMLib.Algebraic RAMLib.Registers
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n w p : ℕ} {x : ℝ} {s : D}

def prepare (n : ℕ) : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.alu .wordAdd 16 ![3,1])) (.op (.const 0 (.word n)))

def factors : Block :=
  .seq (.op (.alu .add 7 ![3,3])) <| .seq (checkedDiv 7 19 10) <|
    .seq (.op (.const 15 (.rational 1))) (checkedDiv 15 8 10)

theorem factors_spec {a l : ℝ} (w : ℕ) (sweep : s.regs 3 = .inr a)
    (log : s.regs 8 = .inr l) (score : s.regs 19 = .inr x) :
    ∃ t, Exec w factors s t 10 ∧ t.regs 7 = .inr (2*a/x) ∧ t.regs 15 = .inr l⁻¹ := by
  have first := exec_add (dst := 7) (w := w) sweep sweep
  obtain ⟨d,go,val,_,fr⟩ := checkedDiv_spec (s := s.set 7 (.inr (a+a))) (a := 7) (b := 19)
    (x := a+a) (y := x) (flag := 10) w rfl score (by decide) (by decide)
  obtain ⟨t,run,inv,_,keep⟩ := checkedDiv_spec (s := d.set 15 (.inr 1)) (a := 15) (b := 8)
    (x := 1) (y := l) (flag := 10) w rfl ((fr.reg 8 (by decide)).trans log) (by decide) (by decide)
  rw [two_mul]
  exact ⟨_,first.seq (go.seq (exec_one.seq run)),(keep.reg 7 (by decide)).trans val,
    by simpa only [one_div] using inv⟩

def scales (n : ℕ) : Block :=
  .seq (prepare n) <| .seq (rename (Registers.initial (show 9 ≤ 24 by decide)) Scales.program) factors

theorem scales_spec (hn : 2 ≤ n) (dim : n < 2^w) (price : s.regs 3 = .inl p)
    (safe : p+1 < 2^w) (score : s.regs 19 = .inr x) :
    ∃ t, ExecWithin w (scales n) s t (213+15*Work.bits n) ∧
      t.regs 7 = .inr (2*factor (List.finRange n)/x) ∧
      t.regs 15 = .inr (ell (List.finRange n))⁻¹ ∧ t.regs 16 = .inl (p+1) ∧
      t.mem = s.mem := by
  have prep : ∃ d, Exec w (prepare n) s d 3 ∧ d.regs 16 = .inl (p+1) ∧
      d.regs 0 = .inl n ∧ d.regs 19 = .inr x ∧ d.mem = s.mem :=
    ⟨_,thenDo 2 (exec_word (by omega : 1 < 2^w)) <|
      thenDo 1 (exec_wordAdd (u := p) (v := 1) (by exact price) rfl safe)
        (exec_word dim),rfl,rfl,score,rfl⟩
  obtain ⟨d,init,ptr,input,old,mem⟩ := prep
  obtain ⟨e,comp,a,l,data⟩ := Scales.spec (s := view (Registers.initial
    (show 9 ≤ 24 by decide)) d) hn input dim
  obtain ⟨f,run,eq,k⟩ := invokeWithin (x := d) (show 9 ≤ 24 by decide) comp
  subst e
  obtain ⟨t,last,mul,inv⟩ := factors_spec (s := f) w a l ((k 19 (by decide)).trans old)
  have frame := Frame.scratch last.within {7,10,15} (by decide)
  exact ⟨_,(init.within.seq (run.seq last.within)).mono (by omega),mul,inv,
    (frame.reg 16 (by decide)).trans ((k 16 (by decide)).trans ptr),
    frame.mem_eq.trans (Eq.trans data mem)⟩

end UniformCut.RAM.Assembly
