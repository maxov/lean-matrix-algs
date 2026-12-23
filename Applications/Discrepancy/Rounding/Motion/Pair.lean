import Applications.Discrepancy.Rounding.Motion.Scale

/-! The two rounded increments share their mesh and update
different base coordinates. -/
namespace MatrixDiscrepancy.Algorithm.Motion
open Gaussian.Exact.RAM (Q X Prog Pair finish finish_spec output)
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n w k i B : ℕ} {x r h u z : ℚ} {a : Velocity}
variable {s t : X}

def moveX : Prog :=
  .seq (.op (.alu .mul 18 ![17,15])) <| .seq snap (.op (.alu .add 26 ![13,18]))

def moveR : Prog :=
  .seq increment <| .seq snap (.op (.alu .add 27 ![14,18]))

theorem moveX_spec (w : ℕ) (g : Ready s a) :
    ∃ t, ExecWithin w moveX s t (1+(snapTime a+1)) ∧
      t.regs 26 = .inr (move a).1 ∧ Ready t a := by
  have mul := exec_mul (w := w) (dst := 18) g.dt g.h
  obtain ⟨d,go,z,f⟩ := snap_spec (s := s.set 18 (.inr (dt a.k*a.h))) w rfl g.mesh (sign_bound a)
  have add := exec_add (dst := 26) (w := w) (a := 13) (x := a.x) ((f.reg _ (by decide)).trans g.x) z
  have run : ExecWithin w moveX s _ (1+(snapTime a+1)) :=
    mul.within.seq (go.seq add.within)
  exact ⟨_,run,rfl,g.keep (Frame.scratch run {i : Fin 48 | i < 8 ∨ i = 18 ∨ i = 26}
    (by decide)) (by decide)⟩

theorem moveR_spec (w : ℕ) (g : Ready s a) (first : s.regs 26 = .inr (move a).1) :
    ∃ t, ExecWithin w moveR s t (13+(snapTime a+1)) ∧ Pair t 26 27 (move a) := by
  obtain ⟨b,inc,x,f⟩ := increment_spec w g
  obtain ⟨d,go,z,k⟩ := snap_spec w x ((f.reg _ (by decide)).trans g.mesh) (change_bound a)
  have add := exec_add (dst := 27) (w := w) (a := 14)
    ((k.reg _ (by decide)).trans ((f.reg _ (by decide)).trans g.r)) z
  exact ⟨_,inc.within.seq (go.seq add.within),(k.reg 26 (by decide)).trans
    ((f.reg _ (by decide)).trans first),rfl⟩

def update : Prog := .seq moveX moveR
def updateTime (a : Velocity) := (1+(snapTime a+1))+(13+(snapTime a+1))

theorem update_spec (w : ℕ) (g : Ready s a) :
    ∃ t, ExecWithin w update s t (updateTime a) ∧ Pair t 26 27 (move a) := by
  obtain ⟨b,go,x,h⟩ := moveX_spec w g
  obtain ⟨t,run,out⟩ := moveR_spec w h x
  exact ⟨_,go.seq run,out⟩

end
end MatrixDiscrepancy.Algorithm.Motion
