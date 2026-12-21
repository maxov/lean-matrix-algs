import BitComplexity.Wire.RAM.SizeBound
import BitComplexity.Streaming.Agreement

/-! From raw cells to an address dictionary. The fold writes
consecutive indices on the tapes, starting at zero. -/
namespace BitComplexity.Wire.RAM
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

open Cell

variable {r n w b : ℕ}

abbrev Indexed := ℕ × Table

def insert (a : Indexed) (x : Cell) : Indexed := (a.1+1,(a.1,x)::a.2)

open Proc in
def insertCode : Proc (fun p : Cell × Indexed => insert p.2 p.1) :=
  let n := (snd Cell Indexed).thenDo (fst _ _)
  let t := (snd Cell Indexed).thenDo (snd _ _)
  (n.thenDo inc).pair (((n.pair (fst _ _)).pair t).thenDo (cons _))

def init (l : List Cell) : Cursor := (0,[],(l.foldl insert (0,[])).2)

open Proc in
def initCode : Proc init :=
  (const _ 0).pair ((const _ ([] : Table)).pair
    (((self (List Cell)).pair (const _ ((0,[]) : Indexed))).thenDo
      (insertCode.fold.thenDo (snd _ _))))

def IndexedAt (a : Indexed) (l : List Cell) :=
  a.1 = l.length ∧ ∀ i, read a.2 i = l.getD i (word 0)

theorem IndexedAt.add {a l} (h : IndexedAt a l) (x : Cell) :
    IndexedAt (insert a x) (l++[x]) := by
  refine ⟨by simp [insert,h.1],fun i => ?_⟩
  by_cases e : i = l.length
  · rw [e]
    simp [insert,read,h.1,List.getD_eq_getElem?_getD]
  have ne : i ≠ a.1 := by rw [h.1]; exact e
  have eq : read (insert a x).2 i = read a.2 i := by
    simp [read,insert,List.lookup_cons,beq_eq_false_iff_ne.mpr ne]
  rw [eq,h.2,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD]
  by_cases lt : i < l.length
  · rw [List.getElem?_append_left lt]
  rw [List.getElem?_eq_none (by omega : l.length ≤ i),
    List.getElem?_eq_none (by simp; omega : (l++[x]).length ≤ i)]

theorem indexed (l : List Cell) : IndexedAt (l.foldl insert (0,[])) l := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨rfl,by intro i; simp [read,List.getD_eq_getElem?_getD]⟩
  | append_singleton s a ih => rw [List.foldl_append]; exact ih.add a

theorem init_eq (l : List Cell) :
    state (r := r) (init l) = .initList (.inl 0) (l.map val) := by
  refine State.ext rfl (Data.ext (funext fun _ => rfl) ?_)
  funext i
  change val (read (l.foldl insert (0,[])).2 i) = (l.map val).getD i (.inl 0)
  rw [(indexed l).2,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases l[i]? <;> rfl

end
end BitComplexity.Wire.RAM
