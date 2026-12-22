module
public import Mathlib.Data.Fintype.Prod
public import Algorithms.Foundations.Sequence.Discovery
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Nodup

/-! Reverse order of the physical numbering. A stack populated by a
forward scan uses this order, both globally and within each bucket. -/
@[expose] public section
noncomputable section
namespace RAMLib.Sequence
variable {V α : Type} [Fintype α]

def stackOrder (α : Type) [Fintype α] := (List.ofFn (Fintype.equivFin α).symm).reverse

theorem stackOrder_mem (x : α) : x ∈ stackOrder α := by
  rw [stackOrder,List.mem_reverse,List.mem_ofFn]
  exact ⟨_,(Fintype.equivFin α).symm_apply_apply x⟩

theorem stackOrder_nodup (α : Type) [Fintype α] : (stackOrder α).Nodup := by
  rw [stackOrder,List.nodup_reverse,List.nodup_ofFn]
  exact (Fintype.equivFin α).symm.injective

theorem stackOrder_length (α : Type) [Fintype α] : (stackOrder α).length = Fintype.card α := by
  simp [stackOrder]

/-- A forward scan emits two adjacent records per item. The resulting
stack uses the original numbering even if the product type has a
different enumeration. -/
def pairedOrder (α : Type) [Fintype α] :=
  ((List.ofFn (Fintype.equivFin α).symm) ×ˢ [false,true]).reverse

theorem pairedOrder_mem (x : α × Bool) : x ∈ pairedOrder α := by
  rcases x with ⟨a,b⟩
  rw [pairedOrder,List.mem_reverse,List.mem_product,List.mem_ofFn]
  exact ⟨⟨_,(Fintype.equivFin α).symm_apply_apply a⟩,by cases b <;> simp⟩

theorem pairedOrder_nodup (α : Type) [Fintype α] : (pairedOrder α).Nodup := by
  rw [pairedOrder,List.nodup_reverse]
  apply List.Nodup.product _ (by decide)
  rw [List.nodup_ofFn]
  exact (Fintype.equivFin α).symm.injective

theorem pairedOrder_length (α : Type) [Fintype α] :
    (pairedOrder α).length = Fintype.card (α × Bool) := by
  simp [pairedOrder,List.length_product]

/-- Adjacent positions for the two Boolean tags of each item.
The caller chooses the enumeration of untagged items. -/
def pairedNumbering (f : α → ℕ) (lt : ∀ a, f a < Fintype.card α)
    (inj : Function.Injective f) : α × Bool ≃ Fin (Fintype.card (α × Bool)) := by
  let pos (x : α × Bool) : Fin (Fintype.card (α × Bool)) :=
    ⟨f x.1*2+x.2.toNat,by
      have := lt x.1
      rw [Fintype.card_prod,Fintype.card_bool]
      cases x.2 <;> simp <;> omega⟩
  refine Equiv.ofBijective pos ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨?_,(Fintype.card_fin _).symm⟩)
  rintro ⟨x,b⟩ ⟨y,c⟩ h
  have eq : f x*2+b.toNat = f y*2+c.toNat := congrArg Fin.val h
  have e : f x = f y := by cases b <;> cases c <;> simp at eq <;> omega
  rw [inj e]
  cases b <;> cases c <;> simp_all

def pairedIndex (x : α × Bool) : ℕ :=
  (Fintype.equivFin α x.1).val*2 + x.2.toNat

def pairedEquiv (α : Type) [Fintype α] :=
  pairedNumbering (fun a => (Fintype.equivFin α a).val) (fun _ => Fin.isLt _)
    (Fin.val_injective.comp (Fintype.equivFin α).injective)

theorem pairedIndex_lt (x : α × Bool) : pairedIndex x < Fintype.card (α × Bool) :=
  (pairedEquiv α x).isLt

theorem pairedIndex_injective : Function.Injective (pairedIndex (α := α)) :=
  Fin.val_injective.comp (pairedEquiv α).injective

namespace Buckets
variable [DecidableEq V]

omit [Fintype α] in
theorem group_complete {xs : List α} (nd : xs.Nodup) (all : ∀ x, x ∈ xs)
    (key : α → V) (v : V) (x : α) : x ∈ group key xs v ↔ key x = v := by
  rw [(group_spec key _ nd).mem,and_iff_right (all x)]

theorem length_group_complete [DecidableEq α] {xs : List α} (nd : xs.Nodup) (all : ∀ x, x ∈ xs)
    (key : α → V) (v : V) :
    (group key xs v).length = (Finset.univ.filter (fun x => key x = v)).card := by
  have eq : (group key xs v).toFinset = Finset.univ.filter (fun x => key x = v) := by
    ext
    simp [group_complete nd all]
  rw [← eq,List.toFinset_card_of_nodup ((group_spec key _ nd).unique v)]

theorem stackOrder_group (key : α → V) (v : V) (x : α) :
    x ∈ group key (stackOrder α) v ↔ key x = v :=
  group_complete (stackOrder_nodup α) stackOrder_mem key v x

theorem stackOrder_length_group [DecidableEq α] (key : α → V) (v : V) :
    (group key (stackOrder α) v).length = (Finset.univ.filter (fun x => key x = v)).card :=
  length_group_complete (stackOrder_nodup α) stackOrder_mem key v

omit [Fintype α] in
theorem Chain.map {β : Type} {next : α → Option α} {other : β → Option β}
    {xs : List α} (h : Chain next xs) (f : α → β) (eq : ∀ x, other (f x) = (next x).map f) :
    Chain other (xs.map f) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rw [List.map_cons]
    exact ⟨by rw [eq,h.1,List.head?_map],ih h.2⟩

end Buckets
end RAMLib.Sequence
