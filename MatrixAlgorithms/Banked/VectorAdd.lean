import RealRAM.Layouts
import MatrixAlgorithms.Banked.Vector

namespace RealRAM.VectorAdd
noncomputable section

abbrev Input := PairInput
abbrev Output := Packed

def sum (a : Input) : Output := ⟨a.n, a.x + a.y⟩
def budget (a : Input) := 3 + 9 * a.n

def placedBody (x y out : ℕ) : Cmd 1 :=
  .store out (.index 0) (.add (.load x (.index 0)) (.load y (.index 0)))

def placed (x y out : ℕ) : Program := .forRange (.load 0 (.lit 0)) (placedBody x y out)

def inputs := pairLayout 1 2 (by decide)
/-- The two independent inputs require distinct banks. The destination
may alias either source because tabulation reads before overwriting. -/
def atBanks (x y out : ℕ) (ne : x ≠ y) :
    Algorithm (pairLayout x y ne) (vectorLayout out) (GraphOf sum) budget (scalarBank out) where
  program := placed x y out
  correct := by
    intro a s hs
    obtain ⟨⟨f,h⟩,tm⟩ := tabulate_spec (ext := false) emptyEnv s (.load 0 (.lit 0)) out
      (.add (.load x (.index 0)) (.load y (.index 0))) (a.x + a.y) hs.1
      (fun i t fr eq => congrArg₂ (· + ·) ((fr.cell i eq x).trans (hs.2.1 i))
        ((fr.cell i eq y).trans (hs.2.2 i))) s rfl
    refine ⟨⟨f.frame, _, rfl, ?_, h⟩, ?_⟩
    · change _ = a.n
      exact (congrFun (congrFun f.nat 0) 0).trans hs.1
    · change _ ≤ 3 + 9 * a.n
      rw [Nat.mul_comm 9]
      exact tm

end
end RealRAM.VectorAdd
