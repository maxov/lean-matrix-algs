import Applications.Discrepancy.Rounding.Motion.Power

/-! Round to the nearest point of the dyadic mesh, including the
original convention at negative half-integers. -/
namespace MatrixDiscrepancy.Algorithm.Motion
open Gaussian.Exact.RAM (Q X Prog Pair finish finish_spec output)
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n w k i B : ℕ} {x r h u z : ℚ} {a : Velocity}
variable {s t : X}

def slots : Fin 7 ↪ Fin 48 := Fin.castLEEmb (by decide)

def snap : Prog :=
  .seq (.op (.alu .mul 0 ![18,12])) <| .seq (.op (.const 1 (.rational (1/2)))) <|
  .seq (.op (.alu .add 0 ![0,1])) <| .seq (IntegerSearch.floor slots 7)
    (.op (.alu .div 18 ![3,12]))

def snapTime (a : Velocity) := 1+(1+(1+(IntegerSearch.floorCost (bound a)+1)))

abbrev changes : Set (Fin 48) := {i | i < 8 ∨ i = 18}

theorem snap_spec (w : ℕ) (val : s.regs 18 = .inr z)
    (mesh : s.regs 12 = .inr (meshDenom a.k:ℚ)) (le : |z| ≤ a.r+5) :
    ∃ t, ExecWithin w snap s t (snapTime a) ∧ t.regs 18 = .inr (rndRat a.k z) ∧
      Frame changes ∅ s t := by
  let d := (meshDenom a.k : ℚ)
  let b := ((s.set 0 (.inr (z*d))).set 1 (.inr (1/2))).set 0 (.inr (z*d+1/2))
  obtain ⟨c,run,out⟩ := IntegerSearch.floor_spec (s := b) (u := slots) (tmp := 7)
    w (by decide) rfl (floor_bound a le)
  have f := Frame.scratch run {i : Fin 48 | i < 8} (by decide)
  have nz : d ≠ 0 := by unfold d meshDenom; positivity
  have read : c.regs 12 = .inr d := (f.reg _ (by decide)).trans mesh
  have div := exec_div (w := w) (dst := 18) (a := 3) out read nz
  unfold d at div
  rw [round_eq_div] at div
  have go : ExecWithin w snap s _ (snapTime a) :=
    (exec_mul val mesh).within.seq <| (Rational.exec_literal w (1/2)).within.seq <|
    (exec_add (x := z*d) (y := 1/2) rfl rfl).within.seq (run.seq div.within)
  exact ⟨_,go,rfl,Frame.scratch go _ (by decide)⟩

end
end MatrixDiscrepancy.Algorithm.Motion
