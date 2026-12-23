module
public import CslibFrontier.Computability.GenericRAM.Encoding
public import CslibFrontier.Foundations.Data.List.RowMajor

/-! Random access to a fixed-width stream. The field proof and the
loop index determine both bounds needed for the memory read. -/
@[expose] public section
namespace RAMLib.Algebraic.Record
open Cslib.GenericRAM
variable {α β : Type*} {xs : List α} {mem : ℕ → β} {p d j : ℕ}

theorem fieldAt {row : α → List β} (h : OutputsSlice mem p (xs.flatMap row))
    (width : ∀ x ∈ xs, (row x).length = d) (i : Fin xs.length)
    (hj : j < d) {v : β} (get : (row (xs.get i))[j]? = some v) :
    mem (p+d*i.val+j) = v := by
  have eq := List.getElem?_flatMap_mul_add _ _ _ width i.isLt hj
  obtain ⟨hi,cell⟩ := List.getElem?_eq_some_iff.mp (eq.trans get)
  rw [Nat.add_assoc,Nat.mul_comm d,h _ hi,cell]

theorem mapAt {f : α → β} (h : OutputsSlice mem p (xs.map f)) (i : Fin xs.length) :
    mem (p+i.val) = f (xs.get i) := by
  rw [h _ (by simp),List.getElem_map]
  rfl

end RAMLib.Algebraic.Record
