import Algorithms.Graph.DynamicForest.Theory.Edges
import Algorithms.Graph.DynamicForest.Theory.Replay

/-! Exhausted outgoing edges. The active worklist covers every zero
edge by a path to a root. After a cut, add the former parent so the
upper piece of every interrupted path remains covered. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest
open Finset Relation Classical
variable {V : Type} {p : V → V → Prop} {s t u v x y : V}
  {D L : V → V → Prop} {xs ys zs : List V}

open RAMLib.Sequence
variable {f : V → ℝ} {a : Index V} {e : Exposure V} {n w : ℕ}

def Dead (p : V → V → Prop) (f : V → ℝ) (u : V) :=
  f u = 0 ∧ ∃ v, p u v

def Survive (p : V → V → Prop) (f : V → ℝ) (u v : V) := p u v ∧ f u ≠ 0

def Pending (p : V → V → Prop) (f : V → ℝ) (xs : List V) :=
  ∀ ⦃u⦄, Dead p f u → ∃ s ∈ xs, Above p s u

def Nonnegative (p : V → V → Prop) (f : V → ℝ) :=
  ∀ ⦃x y⦄, p x y → 0 ≤ f x

theorem Pending.finished (a : Pending p f []) : Survive p f = p := by
  ext x y
  exact and_iff_left_of_imp fun m z => by simpa using a (u := x) ⟨z,y,m⟩

theorem Pending.skip (a : Pending p f (s::xs))
    (none : ∀ x, OnPath p s x → f x ≠ 0) : Pending p f xs := by
  intro x bad
  obtain ⟨y,mem,hit⟩ := a bad
  rcases List.mem_cons.mp mem with rfl|m
  · obtain ⟨v,edge⟩ := bad.2
    exact (none _ ⟨hit,fun h => h v edge⟩ bad.1).elim
  exact ⟨_,m,hit⟩

variable {q : V → V → Prop}

theorem Pending.cut (a : Pending p f xs) (c : Splice q p u v) :
    Pending q f (v::xs) := by
  rintro x ⟨z,y,m⟩
  obtain ⟨s,mem,hit⟩ := a (u := x) ⟨z,y,c.old m⟩
  rcases c.project hit with h|h
  · exact ⟨s,List.mem_cons_of_mem _ mem,h⟩
  exact ⟨v,by simp,c.path.mpr h⟩

theorem Splice.survive (c : Splice q p u v) (zero : f u = 0) :
    Survive q f = Survive p f := by
  ext x y
  simp only [Survive,c.edit]
  grind

theorem detach (h : Rooted p) (edge : p u v) : Splice ((Event.cut u v).next p) p u v := by
  obtain ⟨d,dec⟩ := h.height
  exact ⟨⟨fun _ _ _ a b => h.unique a.1 b.1,d,fun _ _ e => dec e.1⟩,h,
    fun _ m => m.2 ⟨rfl,h.unique m.1 edge⟩,by simp [Event.next]; grind⟩

def zeros [Fintype V] (p : V → V → Prop) (f : V → ℝ) :=
  univ.filter (Dead p f)

theorem Splice.zeros_eq [Fintype V] (c : Splice q p u v) (zero : f u = 0) :
    (zeros p f).card = (zeros q f).card+1 := by
  have eq : zeros p f = insert u (zeros q f) := by
    ext x
    simp only [zeros,Dead,mem_insert,mem_filter,mem_univ,true_and,c.edit]
    grind
  rw [eq,card_insert_of_notMem]
  simp [zeros,Dead]; exact fun _ => c.root

def edgeMin (e : Exposure V) :=
  (e.path.divide (e.path.count-1)).left.minimum?

theorem Accessed.edgeMin (ok : Accessed p D f s e n) (h : Rooted p) (d : Preferred p D)
    [Fintype V] (size : Fintype.card V < 2^w) :
    Bottleneck p s f (DynamicForest.edgeMin e) := by
  obtain ⟨q,t,eq,_,keys⟩ := ok.edges h d
  have pos : e.path.count - 1 = q.length := by rw [← Rope.length,eq]; simp
  have fit := ok.record.fit (d.expose h s) h size
  have left := (Rope.cut_at _ eq pos fit).1
  have best : Best (DynamicForest.edgeMin e) q := left ▸
    (show Best (DynamicForest.edgeMin e) (e.path.divide (e.path.count-1)).left.items from
      Rope.minimum_spec _)
  exact best_iff_path best keys fun x m => ok.record.weights x (eq.symm ▸ List.mem_append_left _ m)

def zeroChild (up : V → Option V) : Option (V × ℝ) → Option (V × V)
  | none => none
  | some (x,d) => if d = 0 then (up x).map (fun y => (x,y)) else none

theorem zeroChild_spec {m : Option (V × ℝ)} {up : V → Option V} (best : Bottleneck p s f m)
    (rep : Represents p up) (pos : Nonnegative p f) :
    match zeroChild up m with
    | none => ∀ x, OnPath p s x → f x ≠ 0
    | some (x,y) => p x y ∧ f x = 0 := by
  cases m with
  | none => exact fun x hit => (best x hit).elim
  | some z =>
    have edge : ∃ y, p z.1 y := by
      by_contra! off
      exact best.1.2 off
    obtain ⟨y,hy⟩ := edge
    simp only [zeroChild,(rep _ _).mpr hy,Option.map_some]
    split_ifs
    next h => exact ⟨hy,best.2.1.trans h⟩
    next ne =>
      intro x hit zero
      exact ne (le_antisymm ((best.2.2 x hit).trans_eq zero) ((pos hy).trans_eq best.2.1))

end GraphAlgorithms.DynamicForest
