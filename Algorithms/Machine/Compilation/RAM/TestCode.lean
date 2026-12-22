import Algorithms.Machine.Compilation.RAM.ScalarValue

/-! Word and field tests. A valid branch consumes the result of
one of these comparisons. -/
namespace BitComplexity.Wire.RAM
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

open Cell

def compare (t : Test) (x y : Cell) : Bool :=
  match t with
  | .wordEq => decide (x.2.1 = y.2.1)
  | .wordLt => decide (x.2.1 < y.2.1)
  | .eq => decide (Q.val x.2.2 = Q.val y.2.2)
  | .lt => decide (Q.val x.2.2 < Q.val y.2.2)

def compareCode {X : Type} [Format X] {f g : X → Cell}
    (x : Proc f) (y : Proc g) (t : Test) : Proc (fun z => compare t (f z) (g z)) :=
  match t with
  | .wordEq => (getN x).eq (getN y)
  | .wordLt => (getN x).lt (getN y)
  | .eq => Q.equal (getQ x) (getQ y)
  | .lt => Q.below (getQ x) (getQ y)

theorem compare_eq (t : Test) (x : Fin 2 → Cell) {b : Bool}
    (h : evalTest (fun a b => some (decide (a < b))) t (val ∘ x) = some b) :
    compare t (x 0) (x 1) = b := by
  cases t <;> simp only [evalTest,Function.comp_apply] at h
  all_goals
    split at h <;> try contradiction
    cases h
    simp only [compare,decide_eq_decide]
    apply iff_of_eq
    congr 1 <;> first | exact word_eq (by assumption) | exact field_eq (by assumption)

end
end BitComplexity.Wire.RAM
