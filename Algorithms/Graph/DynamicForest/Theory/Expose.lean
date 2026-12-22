import Algorithms.Graph.DynamicForest.Theory.Progress

/-! Expose with indexed ropes. Access one path by payload, split it,
and continue from the parent of its last vertex. The natural fuel is
the vertex count. Only the traversed fragments incur splices. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest
open Finset Relation Classical
variable {V : Type} {p : V → V → Prop} {s t u v x y : V}
  {D L : V → V → Prop} {xs ys zs : List V}
open RAMLib.Sequence
variable {shelf : Shelf V} {r z : Rope V} {f : V → ℝ} {w : ℕ} [Fintype V]

def Represents (p : V → V → Prop) (up : V → Option V) :=
  ∀ x y, up x = some y ↔ p x y

structure Exposure (V : Type) where
  store : Shelf V
  path : Rope V
  splices : ℕ

def Exposure.add (e : Exposure V) : Exposure V := {e with splices := e.splices+1}

def climb (up : V → Option V) (w : ℕ) : ℕ → Shelf V → Rope V → Exposure V
  | 0,a,z => ⟨a,z,0⟩
  | n+1,a,z =>
    match z.last?.bind up with
    | none => ⟨a,z,0⟩
    | some v =>
      let (b,t) := a.splice w v z
      (climb up w n b t).add

def expose (up : V → Option V) (w n : ℕ) (a : Shelf V) (s : V) : Exposure V :=
  let (b,t) := a.splice w s .empty
  (climb up w n b t).add

structure Accessed (p D : V → V → Prop) (f : V → ℝ) (s : V) (e : Exposure V) (bound : ℕ) : Prop where
  covers : Covers e.store (access p D s) f
  record : Record e.store (access p D s) f e.path
  start : e.path.keys.head? = some s
  root : ∃ t, e.path.last? = some t ∧ IsRoot p t
  work : e.splices ≤ bound

omit [Fintype V] in
theorem nonempty_top {r : Rope V} (start : r.keys.head? = some s) :
    ∃ t, r.keys.getLast? = some t := by
  cases e : r.keys.getLast? with
  | none => simp [List.getLast?_eq_none_iff.mp e] at start
  | some => exact ⟨_,rfl⟩

variable {up : V → Option V}

theorem climb_spec (h : Rooted p) (d : Preferred p D) (c : Covers shelf D f)
    (size : Fintype.card V < 2^w) (rep : Represents p up) (ok : Record shelf D f r)
    (start : r.keys.head? = some s) (last : r.keys.getLast? = some t)
    (a : Progress p D s t) (n : ℕ) (enough : changes D (access p D s) ≤ n) :
    Accessed p D f s (climb up w n shelf r) (changes D (access p D s)) := by
  induction n generalizing shelf r t D with
  | zero =>
    have rt : IsRoot p t := fun v e =>
      Nat.not_lt_zero _ ((a.decrease h e (ok.path.top last v) last).trans_le enough)
    refine ⟨?_,?_,start,⟨t,r.last_spec.symm.trans last,rt⟩,Nat.zero_le _⟩
    · rw [← a.done rt]; exact c
    · rw [← a.done rt]; exact ok
  | succ n ih =>
    rw [climb,← r.last_spec,last,Option.bind_some]
    cases e : up t with
    | none =>
      have rt : IsRoot p t := fun v m => by
        have := (rep t v).mpr m
        simp [e] at this
      refine ⟨?_,?_,start,⟨t,r.last_spec.symm.trans last,rt⟩,Nat.zero_le _⟩
      · rw [← a.done rt]; exact c
      · rw [← a.done rt]; exact ok
    | some v =>
      have edge := (rep t v).mp e
      have parent : ∀ ⦃u⦄, r.keys.getLast? = some u → p u v :=
        fun _ eq => Option.some.inj (last.symm.trans eq) ▸ edge
      have drop := a.decrease h edge (ok.path.top last v) last
      obtain ⟨c',ok',ys,eq⟩ := c.rewire d h size ok v parent
      let z := (shelf.splice w v r).2
      change z.keys = _ at eq
      have hd : z.keys.head? = some s := by simp [eq,List.head?_append,start]
      obtain ⟨u,hu⟩ := nonempty_top hd
      have reach := ok'.path.before (x := v) (by change v ∈ z.keys; simp [eq]) hu
      have d' := d.patch v parent
      have next := (a.join h edge last).advance d' h reach
      have ans := ih d' c' ok' hd hu next (by omega)
      have target := patch_target (D := D) v r.keys (a.reach.tail edge)
      refine ⟨target ▸ ans.covers,target ▸ ans.record,ans.start,ans.root,?_⟩
      exact Nat.succ_le_of_lt (ans.work.trans_lt drop)

theorem expose_spec (h : Rooted p) (d : Preferred p D) (c : Covers shelf D f)
    (size : Fintype.card V < 2^w) (rep : Represents p up) (s : V) :
    Accessed p D f s (expose up w (Fintype.card V) shelf s)
      (1 + changes D (access p D s)) := by
  have parent : ∀ ⦃u⦄, (Rope.empty : Rope V).keys.getLast? = some u → p u s := by simp
  obtain ⟨c',ok',ys,eq⟩ := c.rewire d h size (.empty ..) s parent
  let r := (shelf.splice w s .empty).2
  change r.keys = [] ++ s::ys at eq
  have hd : r.keys.head? = some s := by simp [eq]
  obtain ⟨u,hu⟩ := nonempty_top hd
  have reach := ok'.path.before (x := s) (by change s ∈ r.keys; simp [eq]) hu
  have d' := d.patch s parent
  have next := (patch_start D h s).advance d' h reach
  have ans := climb_spec h d' c' size rep ok' hd hu next (Fintype.card V) (card_le_univ _)
  have target := patch_target (D := D) s [] (show Above p s s from .refl)
  exact ⟨target ▸ ans.covers,target ▸ ans.record,ans.start,ans.root,
    (Nat.succ_le_succ (ans.work.trans (start_le D h s))).trans (by omega)⟩

end GraphAlgorithms.DynamicForest
