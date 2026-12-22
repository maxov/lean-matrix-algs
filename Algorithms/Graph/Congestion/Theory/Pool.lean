import Algorithms.Graph.Congestion.Theory.SupportOrder
import Algorithms.Graph.Congestion.Theory.Subtract

/-! Unlinked nonzero edges, stored by tail. A link pops the selected
edge. A cycle cancellation updates that entry alone, popping it when
exhausted. Sends never touch this table. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset Relation Classical DynamicForest
variable {V E : Type} [DecidableEq V] [Fintype E] {G : Network V E}
  {f g : E → ℝ} {A : Finset V} {F : Finset E} {s t : V} {cost : V → ℝ}

open RAMLib.Sequence

structure Pool (V E : Type) where
  queues : Buckets V E
  value : E → ℝ

def available (f : E → ℝ) (F : Finset E) (e : E) := f e ≠ 0 ∧ e ∉ F

structure Queued (G : Network V E) (f : E → ℝ) (F : Finset E) (a : Pool V E) : Prop where
  stored : a.queues.Stores (available f F) (G.tailAt f)
  value : ∀ e, available f F e → a.value e = f e

def pool [Fintype V] (G : Network V E) (f : E → ℝ) : Pool V E :=
  ⟨Buckets.group (G.tailAt f) (G.flowStack f),f⟩

def Pool.remove (a : Pool V E) (v : V) : Pool V E := {a with queues := a.queues.pop v}

def Pool.cancel (a : Pool V E) (v : V) (e : E) (q : ℝ) : Pool V E :=
  let r := a.value e - (if 0 < a.value e then q else -q)
  if r = 0 then a.remove v else {a with value := Function.update a.value e r}

theorem pool_spec [Fintype V] (G : Network V E) (f : E → ℝ) : G.Queued f ∅ (G.pool f) := by
  refine ⟨(Buckets.group_spec _ _ (G.flowStack_unique f)).change ?_ (by simp),by simp [pool]⟩
  simp [available]

variable {a : Pool V E} {e : E} {xs : List E} {j : E → ℝ}

omit [DecidableEq V] [Fintype E] in
theorem Queued.head (ok : G.Queued f F a) (hd : a.queues t = e::xs) :
    available f F e ∧ G.tailAt f e = t ∧ a.value e = f e := by
  obtain ⟨m,atT⟩ := (ok.stored.mem t e).mp (by simp [hd])
  exact ⟨m,atT,ok.value _ m⟩

omit [Fintype E] in
theorem Queued.link (ok : G.Queued f F a) (hd : a.queues t = e::xs) :
    G.Queued f (insert e F) (a.remove t) := by
  refine ⟨(ok.stored.pop hd).change ?_ (by simp),?_⟩
  · intro i; simp [available]; grind
  · intro i m
    exact ok.value _ ⟨m.1,fun h => m.2 (mem_insert_of_mem h)⟩

omit [DecidableEq V] in
theorem residual_available (f j : E → ℝ) (F : Finset E) (i : E) :
    available (f-j) (F ∩ live (f-j)) i ↔ (f-j) i ≠ 0 ∧ i ∉ F := by
  simp [available]
  grind

omit [DecidableEq V] in
theorem Queued.send (ok : G.Queued f F a) (inside : ∀ i ∉ F, j i = 0) :
    G.Queued (f-j) (F ∩ live (f-j)) a := by
  refine ⟨ok.stored.change ?_ ?_,?_⟩
  · intro i; rw [residual_available]; by_cases m : i ∈ F
    · simp [available,m]
    simp [available,m,inside i m]
  · intro i m
    simp [tailAt,inside i ((residual_available ..).mp m).2]
  · intro i m
    obtain ⟨ne,off⟩ := (residual_available ..).mp m
    simp [inside i off] at ne ⊢
    exact ok.value i ⟨ne,off⟩

theorem Queued.cancel (ok : G.Queued f F a) (hd : a.queues t = e::xs)
    (sub : live g ⊆ F) {q : ℝ}
    (pay : ∀ i, |f i-loopFlow f g e q i| + |loopFlow f g e q i| = |f i|) :
    let r := f-loopFlow f g e q
    G.Queued r (F ∩ live r) (a.cancel t e q) := by
  let r := f-loopFlow f g e q
  obtain ⟨av,_,val⟩ := ok.head hd
  have ge : g e = 0 := by
    by_contra bad
    exact av.2 (sub ((mem_live _ _).mpr bad))
  have rest (i) (off : i ∉ F) (ne : i ≠ e) : r i = f i := by
    have zero : g i = 0 := by
      by_contra bad
      exact off (sub ((mem_live _ _).mpr bad))
    simp [r,loopFlow,ne,zero]
  have atE : a.value e - (if 0 < a.value e then q else -q) = r e := by
    simp [r,loopFlow,val,ge]
  have orient (i) (m : available r (F ∩ live r) i) : G.tailAt r i = G.tailAt f i :=
    (same_tail G pay m.1).1
  unfold Pool.cancel
  simp only [atE]
  split
  next z =>
    refine ⟨(ok.stored.pop hd).change ?_ orient,?_⟩
    · intro i
      rw [residual_available]
      change r i ≠ 0 ∧ _ ↔ _
      by_cases ne : i = e
      · subst i; simp [z]
      by_cases off : i ∉ F
      · simp [rest i off ne,ne,available,off]
      simp [available,not_not.mp off]
    · intro i m
      obtain ⟨nz,off⟩ := (residual_available ..).mp m
      have ne : i ≠ e := fun eq => nz (eq.symm ▸ z)
      have same := rest i off ne
      exact (ok.value i ⟨same ▸ (show r i ≠ 0 from nz),off⟩).trans same.symm
  next nz =>
    refine ⟨ok.stored.change ?_ orient,?_⟩
    · intro i
      rw [residual_available]
      change r i ≠ 0 ∧ _ ↔ _
      by_cases ne : i = e
      · subst i; simp [nz,av,av.2]
      by_cases off : i ∉ F
      · simp [rest i off ne,available,off]
      simp [available,not_not.mp off]
    · intro i m
      obtain ⟨nonzero,off⟩ := (residual_available ..).mp m
      change Function.update a.value e (r e) i = r i
      by_cases ne : i = e
      · subst i; simp
      have same := rest i off ne
      rw [Function.update_of_ne ne]
      exact (ok.value i ⟨same ▸ (show r i ≠ 0 from nonzero),off⟩).trans same.symm

end GraphAlgorithms.Congestion.Network
