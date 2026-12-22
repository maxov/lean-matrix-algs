import Algorithms.Graph.DynamicForest.Theory.Expose

/-! Execute a legal trace of root queries, links and cuts on a preferred
path representation. Each operation reports the root of its focus
before changing the parent table. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest
open Finset Relation Classical
variable {V : Type} {p : V → V → Prop} {s t u v x y : V}
  {D L : V → V → Prop} {xs ys zs : List V}

open RAMLib.Sequence

structure Index (V : Type) where
  up : V → Option V
  paths : Shelf V

def Index.init (f : V → ℝ) : Index V :=
  ⟨fun _ => none,⟨fun _ _ => none,fun x => Rope.pack (Tree.leaf (x,f x))⟩⟩

def Event.update (up : V → Option V) : Event V → V → Option V
  | .expose _ => up
  | .link u v => fun x => if x = u then some v else up x
  | .cut u _ => fun x => if x = u then none else up x

def execute (w n : ℕ) : Index V → List (Event V) → List (Option V) × ℕ
  | _,[] => ([],0)
  | a,e::es =>
    let z := expose a.up w n a.paths e.focus
    let (out,k) := execute w n ⟨e.update a.up,z.store⟩ es
    (z.path.last?::out,z.splices+k)

def Answers (p : V → V → Prop) : List (Event V) → List (Option V) → Prop
  | [],[] => True
  | e::es,t::out =>
    (∃ v, t = some v ∧ Above p e.focus v ∧ IsRoot p v) ∧ Answers (e.next p) es out
  | _,_ => False

structure Index.Valid (a : Index V) (p D : V → V → Prop) (f : V → ℝ) : Prop where
  parent : Represents p a.up
  paths : Covers a.paths D f
  pref : Preferred p D

theorem Index.initial (f : V → ℝ) :
    (Index.init f).Valid (fun _ _ => False) (fun _ _ => False) f := by
  refine ⟨by simp [Represents,init],?_,⟨by simp,by simp⟩⟩
  intro x
  refine ⟨Rope.pack (Tree.leaf (x,f x)),by simp [Rope.keys],⟨⟨trivial,rfl⟩,?_⟩,
    ⟨by simp [Tree.keys],by simp,by simp⟩,by simp [Weights]⟩
  intro h y eq
  change some (0,x) = some (h,y) at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  rfl

variable {e : Event V} {es : List (Event V)} {a : Index V} {f : V → ℝ}

theorem Legal.tail (l : Legal p (e::es)) : Legal (e.next p) es := by
  cases l with
  | expose _ rest => exact rest
  | link edge rest => rwa [edge.link_eq]
  | cut edge rest => rwa [edge.cut_eq]

theorem Legal.update (l : Legal p (e::es)) (valid : a.Valid p D f) :
    Represents (e.next p) (e.update a.up) ∧ Preferred (e.next p) (access p D e.focus) := by
  cases l with
  | expose s rest => exact ⟨valid.parent,valid.pref.expose rest.rooted s⟩
  | @link p q u v es edge rest =>
    rw [edge.link_eq]
    refine ⟨?_,edge.link valid.pref⟩
    intro x y
    rw [edge.edit]
    by_cases eq : x = u
    · subst x; simp [Event.update,edge.root y,eq_comm]
    simp [Event.update,eq,valid.parent x y]
  | @cut p q u v es edge rest =>
    rw [edge.cut_eq]
    refine ⟨?_,edge.cut valid.pref⟩
    intro x y
    by_cases eq : x = u
    · subst x; simp [Event.update,edge.root y]
    simp [Event.update,eq,valid.parent x y,edge.edit]

variable [Fintype V] {w : ℕ}

theorem Legal.execute_spec (l : Legal p es) (valid : a.Valid p D f)
    (size : Fintype.card V < 2^w) :
    let out := execute w (Fintype.card V) a es
    Answers p es out.1 ∧ out.2 ≤ edits p D es := by
  induction es generalizing p D a with
  | nil => exact ⟨trivial,le_rfl⟩
  | cons e es ih =>
    have spec := expose_spec l.rooted valid.pref valid.paths size valid.parent e.focus
    obtain ⟨parent,pref⟩ := l.update valid
    have rest := ih l.tail (a := ⟨e.update a.up,_⟩) (D := access p D e.focus)
      ⟨parent,spec.covers,pref⟩
    obtain ⟨v,last,rt⟩ := spec.root
    have chain := spec.record.path
    have old := (valid.pref.expose l.rooted e.focus).lift
      (chain.before (List.mem_of_mem_head? spec.start) ((Rope.last_spec _).trans last))
    exact ⟨⟨⟨v,last,old,rt⟩,rest.1⟩,Nat.add_le_add spec.work rest.2⟩

theorem Legal.execute_bound (l : Legal p es) (valid : a.Valid p D f)
    (size : Fintype.card V < 2^w) :
    (execute w (Fintype.card V) a es).2 ≤ es.length * (1+3*w) + potential p D :=
  (l.execute_spec valid size).2.trans (l.edits_le valid.pref size)

end GraphAlgorithms.DynamicForest
