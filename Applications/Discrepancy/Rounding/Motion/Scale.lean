import Applications.Discrepancy.Rounding.Motion.Snap

/-! Compute the unrounded second increment, including both terms
of the trial mass. The radius lower bound justifies division. -/
namespace MatrixDiscrepancy.Algorithm.Motion
open Gaussian.Exact.RAM (Q X Prog Pair finish finish_spec output)
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n w k i B : ℕ} {x r h u z : ℚ} {a : Velocity}
variable {s t : X}

structure Ready (s : X) (a : Velocity) : Prop where
  mesh : s.regs 12 = .inr (meshDenom a.k:ℚ)
  x : s.regs 13 = .inr a.x
  r : s.regs 14 = .inr a.r
  h : s.regs 15 = .inr a.h
  u : s.regs 16 = .inr a.u
  dt : s.regs 17 = .inr (Motion.dt a.k)

theorem Ready.keep {R : Set (Fin 48)} (g : Ready s a) (f : Frame R ∅ s t)
    (safe : ∀ i, 12 ≤ i → i ≤ 17 → i ∉ R) : Ready t a :=
  ⟨(f.reg _ (safe _ (by decide) (by decide))).trans g.mesh,
    (f.reg _ (safe _ (by decide) (by decide))).trans g.x,
    (f.reg _ (safe _ (by decide) (by decide))).trans g.r,
    (f.reg _ (safe _ (by decide) (by decide))).trans g.h,
    (f.reg _ (safe _ (by decide) (by decide))).trans g.u,
    (f.reg _ (safe _ (by decide) (by decide))).trans g.dt⟩

def weight : Prog :=
  .seq (.op (.alu .mul 18 ![15,15])) <| .seq (.op (.alu .mul 19 ![16,16])) <|
  .seq (.op (.alu .mul 18 ![14,18])) <| .seq (.op (.const 20 (.rational 4))) <|
  .seq (.op (.alu .mul 19 ![20,19])) <| .seq (.op (.alu .div 19 ![19,14]))
    (.op (.alu .add 18 ![18,19]))

theorem weight_spec (w : ℕ) (g : Ready s a) :
    ∃ t, Exec w weight s t 7 ∧ t.regs 18 = .inr (mass a.r a.h a.u) ∧ Ready t a := by
  have pos : a.r ≠ 0 := by linarith [a.pos]
  have aux : ∃ t, Exec w weight s t 7 ∧ t.regs 18 = .inr (mass a.r a.h a.u) := by
    rw [mass,pow_two,pow_two]
    exact ⟨_,thenDo 6 (exec_mul g.h g.h) <|
      thenDo 5 (exec_mul (x := a.u) (y := a.u) (by exact g.u) (by exact g.u)) <|
      thenDo 4 (exec_mul (x := a.r) (y := a.h*a.h) (by exact g.r) rfl) <|
      thenDo 3 (Rational.exec_literal w 4) <|
      thenDo 2 (exec_mul (x := 4) (y := a.u*a.u) rfl rfl) <|
      thenDo 1 (exec_div (x := 4*(a.u*a.u)) (y := a.r) rfl (by exact g.r) pos)
        (exec_add (x := a.r*(a.h*a.h)) (y := 4*(a.u*a.u)/a.r) rfl rfl),rfl⟩
  obtain ⟨_,go,out⟩ := aux
  exact ⟨_,go,out,g.keep (Frame.scratch go.within {18,19,20} (by decide)) (by decide)⟩

def increment : Prog :=
  .seq weight <| .seq (.op (.alu .mul 19 ![17,17])) <|
  .seq (.op (.const 20 (.rational 24))) <| .seq (.op (.alu .div 19 ![19,20])) <|
  .seq (.op (.alu .mul 19 ![19,18])) <| .seq (.op (.alu .mul 18 ![17,16]))
    (.op (.alu .sub 18 ![18,19]))

theorem increment_spec (w : ℕ) (g : Ready s a) :
    ∃ t, Exec w increment s t 13 ∧ t.regs 18 = .inr (change a.k a.r a.h a.u) ∧
      Frame {18,19,20} ∅ s t := by
  obtain ⟨b,go,out,d⟩ := weight_spec w g
  let z := dt a.k
  let m := mass a.r a.h a.u
  have aux : ∃ t, Exec w increment s t 13 ∧ t.regs 18 = .inr (change a.k a.r a.h a.u) := by
    rw [change,pow_two]
    exact ⟨_,thenDo 6 go <| thenDo 5 (exec_mul d.dt d.dt) <|
      thenDo 4 (Rational.exec_literal w 24) <|
      thenDo 3 (exec_div (x := z*z) (y := 24) rfl rfl (by decide)) <|
      thenDo 2 (exec_mul (x := z*z/24) (y := m) rfl (by exact out)) <|
      thenDo 1 (exec_mul (x := z) (y := a.u) (by exact d.dt) (by exact d.u))
        (exec_sub (x := z*a.u) (y := z*z/24*m) rfl rfl),rfl⟩
  obtain ⟨_,run,val⟩ := aux
  exact ⟨_,run,val,Frame.scratch run.within _ (by decide)⟩

end
end MatrixDiscrepancy.Algorithm.Motion
