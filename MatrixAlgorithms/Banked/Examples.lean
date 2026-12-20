import MatrixAlgorithms.Banked.VectorAdd
import MatrixAlgorithms.Banked.Dot

namespace RealRAM
noncomputable section

namespace PairInput
open VectorAdd

theorem add_time : ComputableWithin inputs outputs (GraphOf sum) budget := computable

theorem dot_time : ComputableWithin inputs (scalarLayout 3) (GraphOf Dot.dot)
    (fun a => Dot.budget a.n) :=
  (Dot.algorithm 1 2 3 (by decide) (by decide) (by decide)).computable

theorem dot_not_free : ¬ ComputableWithin inputs (scalarLayout 3) (GraphOf Dot.dot) (fun _ => 0) := by
  rintro ⟨_, ⟨p⟩⟩
  let a : PairInput := ⟨0, 0, 0⟩
  let s : Memory := ⟨fun _ _ => 0, fun _ _ => 1⟩
  obtain ⟨⟨_, _, rfl, out⟩, time⟩ := p.correct a s ⟨rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  rw [zeroSteps _ _ _ (Nat.eq_zero_of_le_zero time)] at out
  change (1 : ℝ) = dotProduct (0 : Vec 0) (0 : Vec 0) at out
  simp at out

theorem add_linear (L : Filter PairInput) :
    ComputableInO inputs outputs (GraphOf sum) L (fun a => a.n + 1) := linear L

theorem dot_linear (L : Filter PairInput) :
    ComputableInO inputs (scalarLayout 3) (GraphOf Dot.dot) L (fun a => a.n + 1) :=
  dot_time.bigO L _ 12 (fun a => by unfold Dot.budget; omega)

theorem squared_sum :
    ComputableWithin inputs (scalarLayout 4) (GraphOf fun a => dotProduct (a.x + a.y) (a.x + a.y))
      (fun a => budget a + Dot.budget a.n) := (Dot.square.comp algorithm).computable

end PairInput

end
end RealRAM
