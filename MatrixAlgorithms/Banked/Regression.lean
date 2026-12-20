import MatrixAlgorithms.Banked.Dot
import MatrixAlgorithms.Banked.VectorAdd
import Mathlib.Tactic.NormNum

/-! Syntax rejection, exact measurements and semantic counterexamples.
Run with `lake env lean MatrixAlgorithms/Banked/Regression.lean`. -/
namespace RealRAM.Regression
noncomputable section

#guard_msgs (drop info) in
#check_failure (.index 0 : NatExpr 0)

#guard_msgs (drop info) in
#check_failure (.forRange (.lit 2) (fun _ : ℕ => (Cmd.skip : Cmd 1)) : Program)

#guard_msgs (drop info) in
#check_failure (.quot (.lit 4) (.lit 2) : NatExpr 0)

-- Dot.square consumes bank 3, but the addition here produces bank 4.
#guard_msgs (drop info) in
#check_failure Dot.square.comp (VectorAdd.atBanks 1 2 4 (by decide))

def junk : Memory := ⟨fun _ _ => 10000, fun _ _ => 99⟩
def measure (p : Program) := (run p emptyEnv junk).usage

example : measure (.forRange (.lit 0) (.storeNat 600 (.lit 500) (.lit 400))) = ⟨2,0⟩ := rfl

-- Snapshot the bound before overwriting its cell.
example : (run (.forRange (.load 0 (.lit 0)) (.storeNat 0 (.lit 0) (.lit 0)) : Program)
    emptyEnv (junk.writeNat 0 0 2)).usage = ⟨13,2⟩ := rfl

example : (run VectorAdd.program emptyEnv (junk.writeNat 0 0 0)).usage = ⟨3,0⟩ := rfl
example : (run VectorAdd.program emptyEnv (junk.writeNat 0 0 3)).usage = ⟨30,3⟩ := rfl
example : VectorAdd.twiceAlgorithm.program =
    (VectorAdd.program ;; VectorAdd.placed 3 2 4) := rfl

def nested : Program :=
  .forRange (.lit 2) (.forRange (.lit 3)
    (.storeNat 4 (.add (.mul (.index 1) (.lit 9)) (.index 0))
      (.sub (.mul (.lit 6) (.lit 7)) (.lit 40))))

-- Six stores. The largest natural is an intermediate that is then reduced.
example : measure nested = ⟨88,42⟩ := rfl
example : (run nested emptyEnv junk).value.nat 4 11 = 2 := rfl
example : (run nested emptyEnv junk).value.nat 4 12 = 10000 := rfl

example : measure (.branch (.eq (.lit 2) (.lit 2)) (.store 6 (.lit 0) .one)
    (.forRange (.lit 400) (.store 700 (.lit 50) .zero))) = ⟨7,6⟩ := rfl

example : measure (.store 3 (.lit 0) (.cast (.load 2 (.lit 4)))) = ⟨5,10000⟩ := rfl
example : measure (.guardedLoop (.lit 0) (.lt (.lit 300) (.lit 400)) .skip) = ⟨2,0⟩ := rfl
example : measure (.guardedLoop (.lit 8) (.lt (.lit 1) (.lit 9))
    (.store 700 (.lit 0) .zero)) = ⟨6,9⟩ := rfl

-- One body, two tests, including the successful stopping test.
example : (run (.guardedLoop (.lit 8) (.eq (.load 0 (.lit 0)) (.lit 1))
    (.storeNat 0 (.lit 0) (.lit 1)) : Program) emptyEnv (junk.writeNat 0 0 0)).usage =
    ⟨17,8⟩ := rfl

example : (ScalarExpr.read emptyEnv junk (.div .one .zero : ScalarExpr 0)) = 0 := by
  simp [ScalarExpr.read]

theorem wrongBank :
    ¬ ∀ a s, (vectorLayout 3).holds a s → (vectorLayout 4).holds a s := by
  intro h
  let s : Memory := ⟨fun _ _ => 1, fun b _ => if b = 3 then 0 else 1⟩
  have bad : (1 : ℝ) = 0 :=
    (h ⟨1,0⟩ s ⟨rfl,fun _ => rfl⟩).2 ⟨0,by decide⟩
  exact one_ne_zero bad

theorem clobber :
    ¬ Frame (scalarBank 3) junk
      (run (.store 2 (.lit 0) .zero : Program) emptyEnv junk).value := by
  intro fr
  have bad := congrFun (fr.scalar 2 (by simp [scalarBank])) 0
  change (0 : ℝ) = 99 at bad
  norm_num at bad

end
end RealRAM.Regression
