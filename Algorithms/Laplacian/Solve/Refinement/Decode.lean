import Algorithms.Laplacian.Solve.Refinement.Residual

/-! Recover an accepted vector from a checked solver's output slice.
The final comparison also rejects malformed lengths, tags and flags. -/
noncomputable section
namespace GraphAlgorithms.Refinement
open MatrixAlgorithms Cslib.GenericRAM Cslib.GenericRAM.Algebraic

def acceptedVector (n : ℕ) (xs : List (ℕ ⊕ ℝ)) : Option (Vec n) :=
  let y : Vec n := fun i => match xs[i.val+1]? with
    | some (.inr x) => x
    | _ => 0
  if xs = checkedEnc.encode (List.ofFn y,true) then some y else none

theorem acceptedVector_encode {n : ℕ} (y : Vec n) :
    acceptedVector n (checkedEnc.encode (List.ofFn y,true)) = some y := by
  let xs := checkedEnc.encode (List.ofFn y,true)
  have cell (i : Fin n) : xs[i.val+1]? = some (.inr (y i)) := by
    change (vectorEnc.encode (List.ofFn y) ++ encBool.encode true)[i.val+1]? = _
    rw [vector_cells,List.cons_append,List.getElem?_cons_succ,
      List.getElem?_append_left (by simp),List.getElem?_eq_getElem (by simp),List.getElem_ofFn]
  change acceptedVector n xs = _
  simp only [acceptedVector,cell]
  simp [xs]

theorem acceptedVector_iff {n : ℕ} {xs : List (ℕ ⊕ ℝ)} {y : Vec n} :
    acceptedVector n xs = some y ↔ xs = checkedEnc.encode (List.ofFn y,true) := by
  refine ⟨?_,fun h => h.symm ▸ acceptedVector_encode y⟩
  unfold acceptedVector
  dsimp only
  split
  · next h =>
    intro eq
    cases Option.some.inj eq
    exact h
  · simp

end GraphAlgorithms.Refinement
