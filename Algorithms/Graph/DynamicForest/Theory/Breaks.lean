import Algorithms.Graph.DynamicForest.Theory.Heavy

/-! Along a root path, every failure to follow a heavy child doubles
the subtree size. Include the initial vertex in the count. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest
open Finset Relation Classical
variable {V : Type} {p : V → V → Prop} {s t u v x y : V}
  [Fintype V]

def breaks (p : V → V → Prop) (s : V) :=
  (ancestors p s).filter fun v => ¬ ∃ x, Above p s x ∧ Heavy p x v

@[simp] theorem mem_breaks : v ∈ breaks p s ↔
    Above p s v ∧ ¬ ∃ x, Above p s x ∧ Heavy p x v := by simp [breaks]

theorem Rooted.prefix (h : Rooted p) (r : Above p s t) :
    2^((breaks p s ∩ descendants p t).card) ≤ 2*mass p t := by
  induction r with
  | refl =>
    have sub : breaks p s ∩ descendants p s ⊆ {s} := by
      intro v m
      obtain ⟨a,b⟩ := mem_inter.mp m
      rcases (mem_breaks.mp a).1.cases_head with eq|⟨x,e,r⟩
      · exact mem_singleton.mpr eq.symm
      exact (h.no_return e (r.trans (mem_descendants.mp b))).elim
    have len := card_le_card sub
    rw [card_singleton] at len
    exact (Nat.pow_le_pow_right (by decide) len).trans (by have := mass_pos p s; omega)
  | @tail u v r e ih =>
    have part : breaks p s ∩ descendants p v ⊆ insert v (breaks p s ∩ descendants p u) := by
      intro x m
      obtain ⟨a,b⟩ := mem_inter.mp m
      rcases (mem_descendants.mp b).cases_tail with eq|⟨y,w,z⟩
      · exact mem_insert.mpr (.inl eq.symm)
      have eq := h.same_child e z r ((mem_breaks.mp a).1.trans w)
      exact mem_insert_of_mem (mem_inter.mpr ⟨a,mem_descendants.mpr (eq.symm ▸ w)⟩)
    by_cases a : Heavy p u v
    · have sub : breaks p s ∩ descendants p v ⊆ breaks p s ∩ descendants p u := by
        intro x m
        rcases mem_insert.mp (part m) with rfl|b
        · exact ((mem_breaks.mp (mem_inter.mp m).1).2 ⟨u,r,a⟩).elim
        exact b
      exact (Nat.pow_le_pow_right (by decide) (card_le_card sub)).trans
        (ih.trans (Nat.mul_le_mul_left _ (mass_le e)))
    have le := (card_le_card part).trans (card_insert_le _ _)
    have big : 2*mass p u ≤ mass p v := le_of_not_gt fun k => a ⟨e,k⟩
    apply (Nat.pow_le_pow_right (by decide) le).trans
    rw [Nat.pow_succ]
    omega

def IsRoot (p : V → V → Prop) (t : V) := ∀ x, ¬ p t x

omit [Fintype V] in
theorem exists_root (h : Rooted p) (s : V) : ∃ t, Above p s t ∧ IsRoot p t := by
  obtain ⟨d,dec⟩ := h.height
  suffices ∀ k x, d x ≤ k → ∃ t, Above p x t ∧ IsRoot p t from this (d s) s le_rfl
  intro k
  induction k with
  | zero =>
    intro x le
    exact ⟨x,.refl,fun y e => by have := dec e; omega⟩
  | succ k ih =>
    intro x le
    by_cases rt : IsRoot p x
    · exact ⟨x,.refl,rt⟩
    obtain ⟨y,e⟩ := not_forall.mp rt
    have yx := dec (not_not.mp e)
    obtain ⟨t,r,root⟩ := ih y (by omega)
    exact ⟨t,.head (not_not.mp e) r,root⟩

theorem Rooted.break_count (h : Rooted p) (s : V) {b : ℕ} (size : Fintype.card V < 2^b) :
    (breaks p s).card ≤ b := by
  obtain ⟨t,r,rt⟩ := exists_root h s
  have sub : breaks p s ⊆ descendants p t := by
    intro x m
    apply mem_descendants.mpr
    rcases ReflTransGen.total_of_right_unique h.unique (mem_breaks.mp m).1 r with a|a
    · exact a
    rcases a.cases_head with eq|⟨y,e,_⟩
    · exact eq ▸ .refl
    exact (rt y e).elim
  have le := h.prefix r
  rw [inter_eq_left.mpr sub] at le
  have top : mass p t < 2^b := (card_le_univ _).trans_lt size
  by_contra! gt
  have bad := Nat.pow_le_pow_right (by decide : 0 < 2) (show b+1 ≤ (breaks p s).card from gt)
  rw [Nat.pow_succ] at bad
  omega

end GraphAlgorithms.DynamicForest
