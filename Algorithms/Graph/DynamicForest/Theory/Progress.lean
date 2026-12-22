import Algorithms.Graph.DynamicForest.Theory.Rewire

/-! After exposing up to t, only strict ancestors of t can still have
the wrong preferred child. Following a preferred edge is free. Joining
at a missing edge removes one disagreement. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest
open Finset Relation Classical
variable {V : Type} {p : V → V → Prop} {s t u v x y : V}
  {D L : V → V → Prop} {xs ys zs : List V}

structure Progress (p D : V → V → Prop) (s t : V) : Prop where
  reach : Above p s t
  pending : ∀ ⦃y⦄, changed D (access p D s) y → ∃ v, p t v ∧ Above p v y

theorem agrees (d : Preferred p D) (h : Rooted p)
    (sy : Above p s x) (e : D x y) : ¬changed D (access p D s) y := by
  have target : access p D s x y := by
    rw [access,ite_eq_left (sy.tail (d.sub e))]
    exact ⟨d.sub e,sy⟩
  exact fun bad => bad fun a =>
    ⟨fun m => (d.single e m) ▸ target,fun m => ((d.expose h s).single target m) ▸ e⟩

theorem Progress.advance (a : Progress p D s t) (d : Preferred p D) (h : Rooted p)
    (r : Above D t u) : Progress p D s u := by
  induction r with
  | refl => exact a
  | @tail w u path e ih =>
    refine ⟨ih.reach.tail (d.sub e),?_⟩
    intro y bad
    obtain ⟨v,pv,vy⟩ := ih.pending bad
    obtain rfl := h.unique pv (d.sub e)
    rcases vy.cases_head with eq|next
    · subst y
      exact (agrees d h ih.reach e bad).elim
    exact next

theorem Progress.done (a : Progress p D s t) (rt : IsRoot p t) :
    D = access p D s := by
  funext x y
  apply propext
  by_contra bad
  obtain ⟨v,e,_⟩ := a.pending (y := y) (fun ok => bad (ok x))
  exact rt v e

theorem patch_target (v : V) (zs : List V) (sv : Above p s v) :
    access p (patch D v zs) s = access p D s := by
  funext x y
  by_cases eq : y = v
  · subst y; simp [access,sv]
  simp [access,patch,eq]

theorem patch_progress (sv : Above p s v)
    (prior : ∀ ⦃y⦄, changed D (access p D s) y → Above p v y)
    (atV : ∀ x, zs.getLast? = some x ↔ access p D s x v) :
    Progress p (patch D v zs) s v := by
  refine ⟨sv,?_⟩
  intro y bad
  rw [patch_target v zs sv] at bad
  by_cases eq : y = v
  · subst y
    exact (bad fun x => by simpa [patch] using atV x).elim
  have vy := prior (y := y) (fun a => bad fun x => by simpa [patch,eq] using a x)
  exact vy.cases_head.resolve_left (Ne.symm eq)

theorem patch_start (D : V → V → Prop) (h : Rooted p) (s : V) :
    Progress p (patch D s []) s s := by
  refine patch_progress .refl ?_ ?_
  · intro y bad
    by_contra no
    exact bad fun x => by simp [access,no]
  intro x
  simp only [access,ite_eq_left (show Above p s s from .refl)]
  exact ⟨by simp,fun e => (h.no_return e.1 e.2).elim⟩

theorem Progress.join (a : Progress p D s t) (h : Rooted p) (e : p t v)
    (last : zs.getLast? = some t) : Progress p (patch D v zs) s v := by
  refine patch_progress (a.reach.tail e) ?_ ?_
  · intro y bad
    obtain ⟨u,m,r⟩ := a.pending bad
    exact h.unique m e ▸ r
  intro x
  rw [last,access,ite_eq_left (a.reach.tail e)]
  exact ⟨fun eq => (Option.some.inj eq) ▸ ⟨e,a.reach⟩,fun z =>
    congrArg some (h.same_child e z.1 a.reach z.2)⟩

variable [Fintype V]

theorem patch_change (sv : Above p s v) (qs : Progress p (patch D v zs) s v)
    (h : Rooted p) :
    (univ.filter (changed (patch D v zs) (access p (patch D v zs) s))) ⊆
      (univ.filter (changed D (access p D s))).erase v := by
  intro y hy
  have bad := (mem_filter.mp hy).2
  obtain ⟨u,e,r⟩ := qs.pending bad
  have ne : y ≠ v := fun eq => h.no_return e (eq ▸ r)
  rw [patch_target v zs sv] at bad
  exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,fun ok => bad fun x =>
    by simpa [patch,ne] using ok x⟩⟩

theorem start_le (D : V → V → Prop) (h : Rooted p) (s : V) :
    changes (patch D s []) (access p (patch D s []) s) ≤ changes D (access p D s) :=
  card_le_card ((patch_change .refl (patch_start D h s) h).trans (erase_subset ..))

theorem Progress.decrease (a : Progress p D s t) (h : Rooted p) (e : p t v)
    (top : ¬ D t v) (last : zs.getLast? = some t) :
    changes (patch D v zs) (access p (patch D v zs) s) < changes D (access p D s) := by
  have sub := patch_change (a.reach.tail e) (a.join h e last) h
  apply lt_of_le_of_lt (card_le_card sub)
  apply card_erase_lt_of_mem
  refine mem_filter.mpr ⟨mem_univ _,fun ok => top ((ok t).mpr ?_)⟩
  rw [access,ite_eq_left (a.reach.tail e)]
  exact ⟨e,a.reach⟩

end GraphAlgorithms.DynamicForest
