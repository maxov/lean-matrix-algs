import Algorithms.Matrix.Operator.Family

/-! Attach persistent data after a stored operator. Its length is fixed for each
shape, so the combined encoding remains injective without an extra length word.
The query leaves the extra data intact, including in intermediate states. -/
namespace MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

variable {m n : ℕ}

theorem Implements.append {c : Block} {a : Cells} {A : Vec n →ₗ[ℝ] Vec m} {T : Vec n → ℕ}
    (h : Implements c a A T) (extra : Cells) : Implements c (a ++ extra) A T := by
  intro w p q u s x args space data vec
  obtain ⟨sep,src,room⟩ := space
  rw [List.length_append] at sep
  exact h args ⟨by omega,src,room⟩ (MatrixAlgorithms.split data).1 vec

def Family.attach {F G : Shape} (A : Family F) (store : ∀ {m n}, G m n → Cells)
    (inj : ∀ {m n}, Function.Injective (@store m n))
    (fixed : ∀ {m n} (x y : G m n), (store x).length = (store y).length) :
    Family (fun m n => F m n × G m n) where
  cells a := A.cells a.1 ++ store a.2
  inj := by
    rintro m n ⟨a,x⟩ ⟨b,y⟩ eq
    change A.cells a ++ store x = A.cells b ++ store y at eq
    have same := congrArg List.length eq
    rw [List.length_append,List.length_append,fixed x y] at same
    obtain ⟨left,right⟩ := List.append_inj eq (Nat.add_right_cancel same)
    rw [A.inj left,inj right]
  action a := A.action a.1
  cost a := A.cost a.1
  code := A.code
  correct a := Implements.append (A.correct a.1) _

end
end MatrixAlgorithms.Operator
