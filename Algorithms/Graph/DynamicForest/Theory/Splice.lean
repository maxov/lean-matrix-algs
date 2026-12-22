import Algorithms.Graph.DynamicForest.Theory.Access

/-! Link and cut with an exposure at the parent endpoint. In either
direction the only new credits lie at breaks on the exposed path.
The child endpoint is a root on the side without the edge. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest
open Finset Relation Classical
variable {V : Type} {p : V → V → Prop} {s t u v x y : V}
  {q D : V → V → Prop}

structure Splice (p q : V → V → Prop) (u v : V) : Prop where
  before : Rooted p
  after : Rooted q
  root : IsRoot p u
  edit : ∀ a b, q a b ↔ p a b ∨ a = u ∧ b = v

namespace Splice

theorem edge (e : Splice p q u v) : q u v := (e.edit _ _).mpr (.inr ⟨rfl,rfl⟩)

theorem old (e : Splice p q u v) (h : p x y) : q x y :=
  (e.edit _ _).mpr (.inl h)

theorem lift (e : Splice p q u v) (r : Above p x y) : Above q x y := by
  induction r with
  | refl => exact .refl
  | tail _ a ih => exact ih.tail (e.old a)

theorem project (e : Splice p q u v) (r : Above q x y) :
    Above p x y ∨ Above q v y := by
  induction r with
  | refl => exact .inl .refl
  | tail _ a ih =>
    rcases ih with h|h
    · rcases (e.edit _ _).mp a with m|⟨_,eq⟩
      · exact .inl (h.tail m)
      exact .inr (eq.symm ▸ .refl)
    exact .inr (h.tail a)

theorem path (e : Splice p q u v) : Above p v y ↔ Above q v y := by
  refine ⟨e.lift,fun r => ?_⟩
  induction r with
  | refl => exact .refl
  | tail r a ih =>
    rcases (e.edit _ _).mp a with m|⟨eq,_⟩
    · exact ih.tail m
    exact (e.after.no_return e.edge (eq ▸ r)).elim

theorem same (e : Splice p q u v) (D : V → V → Prop) :
    access p D v = access q D v := by
  funext x y
  by_cases a : Above q v x
  · have ne : x ≠ u := by rintro rfl; exact e.after.no_return e.edge a
    simp [access,e.path,e.edit,ne]
  simp [access,e.path,a]

theorem link (e : Splice p q u v) (d : Preferred p D) : Preferred q (access p D v) := by
  have ok := d.expose e.before v
  exact ⟨fun _ _ a => e.old (ok.sub a),ok.single⟩

theorem cut (e : Splice p q u v) (d : Preferred q D) : Preferred p (access q D v) := by
  have ok := d.expose e.after v
  refine ⟨?_,ok.single⟩
  intro x y m
  rcases (e.edit _ _).mp (ok.sub m) with a|⟨rfl,rfl⟩
  · exact a
  rw [access,ite_eq_left (ReflTransGen.refl)] at m
  exact (e.after.no_return e.edge m.2).elim

variable [Fintype V]

theorem unaffected (e : Splice p q u v) (off : ¬ Above q v y) :
    mass p y = mass q y := by
  have equal : descendants p y = descendants q y := by
    ext x
    rw [mem_descendants,mem_descendants]
    exact ⟨e.lift,fun h => (e.project h).resolve_right off⟩
  exact congrArg card equal

theorem due_off (e : Splice p q u v) (off : ¬ Above q v y) :
    due p D y ↔ due q D y := by
  have eq (x) : Heavy p x y ↔ Heavy q x y := by
    have ne : y ≠ v := fun a => off (a ▸ .refl)
    by_cases m : q x y
    · have no : ¬ Above q v x := fun a => off (a.tail m)
      simp [Heavy,e.edit,ne,e.unaffected no,e.unaffected off]
    have a : ¬p x y := mt e.old m
    simp [Heavy,a,m]
  simp only [due,eq]

theorem link_budget (e : Splice p q u v) (D : V → V → Prop)
    {b : ℕ} (size : Fintype.card V < 2^b) :
    potential q (access p D v) ≤ potential p (access p D v) + b := by
  let A := access p D v
  have sub : univ.filter (due q A) ⊆ univ.filter (due p A) ∪ breaks q v := by
    intro y m
    have d := (mem_filter.mp m).2
    by_cases r : Above q v y
    · refine mem_union_right _ (by_contra fun a => ?_)
      rw [show A = access q D v from e.same D] at d
      exact e.after.after_access r a d
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,(e.due_off r).mpr d⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (e.after.break_count v size) _))

theorem cut_budget (e : Splice p q u v) (D : V → V → Prop)
    {b : ℕ} (size : Fintype.card V < 2^b) :
    potential p (access q D v) ≤ potential q (access q D v) + b := by
  let A := access q D v
  have sub : univ.filter (due p A) ⊆ univ.filter (due q A) ∪ breaks p v := by
    intro y m
    have d := (mem_filter.mp m).2
    by_cases r : Above q v y
    · refine mem_union_right _ (by_contra fun a => ?_)
      rw [show A = access p D v from (e.same D).symm] at d
      exact e.before.after_access (e.path.mpr r) a d
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,(e.due_off r).mp d⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (e.before.break_count v size) _))

end Splice
end GraphAlgorithms.DynamicForest
