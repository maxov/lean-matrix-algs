import Applications.Cut.Nonuniform.Solver.Binary.Machine

/-! A disconnected instance with directed demand. The success statement
mentions only the two weight matrices, confidence and encoded output. -/
namespace Tests.Nonuniform.Machine
open SC SC.Solver SC.Solver.Request BitComplexity.Binary

private def D (i j : Fin 2) : ℚ := if i = 1 ∧ j = 0 then 1 else 0
private abbrev a : Request := ⟨2,0,D,3⟩

example : SamplesInPolyTime law input := machine.1

example : 7/8 ≤ (a.law.toOuterMeasure a.good).toReal := by
  have hc : ∀ i j, 0 ≤ a.C i j := fun _ _ => le_rfl
  have hd : ∀ i j, 0 ≤ a.D i j := by
    intro i j
    change 0 ≤ D i j
    unfold D
    split <;> norm_num
  have h := machine.2 a hc hd ⟨(1 : Fin 2),(0 : Fin 2),by decide,by decide⟩
  exact le_trans (show (7:ℝ)/8 ≤ 1 - (1/2:ℝ)^3 by norm_num) h

example (l : List Bool) : report (a,l) = [1,0] := by
  have z : freeCut a.C a.D = some {(0 : Fin 2)} := by decide +kernel
  simp only [report,Request.cut,run,z]
  decide +kernel

example : output (bits ({0} : Finset (Fin 2))) ≠ output (bits ({1} : Finset (Fin 2))) :=
  fun eq => (by decide : ({0} : Finset (Fin 2)) ≠ {1}) (bits_injective (output.injective eq))

end Tests.Nonuniform.Machine
