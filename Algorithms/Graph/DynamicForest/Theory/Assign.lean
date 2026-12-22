import Algorithms.Foundations.Sequence.Singleton
import Algorithms.Graph.DynamicForest.Theory.Maintain

/-! Before linking a root to a parent, clear the preference at the
root. It is now a singleton and its outgoing weight can be installed
directly. The old weight was only a placeholder. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest
open Finset Relation Classical
variable {V : Type} {p : V → V → Prop} {s t u v x y : V}
  {D L : V → V → Prop} {xs ys zs : List V}

open RAMLib.Sequence
variable {a : Index V} {f : V → ℝ} {q : V → V → Prop} {w : ℕ} [Fintype V]

omit [Fintype V] in
theorem Accessed.singleton {e : Exposure V} {n : ℕ} (ok : Accessed p D f u e n)
    (h : Rooted p) (d : Preferred p D) (rt : IsRoot p u) :
    e.path = Rope.pack (Tree.leaf (u,f u)) := by
  obtain ⟨q,t,eq,_,keys⟩ := ok.edges h d
  have empty : q = [] := by
    cases q with
    | nil => rfl
    | cons x xs =>
      have hit := (keys x.1).mp (by simp)
      rcases hit.1.cases_head with rfl|⟨v,edge,_⟩
      · exact (hit.2 rt).elim
      exact (rt v edge).elim
  subst q
  have start := ok.start
  simp [Rope.keys,eq] at start
  subst t
  exact Rope.of_singleton eq

def assign (a : Index V) (w n : ℕ) (u : V) (k : ℝ) : Index V × ℕ :=
  let e := a.view w n u
  (⟨a.up,e.store.replace u k⟩,e.splices)

theorem Index.Valid.assign (ok : a.Valid p D f) (h : Rooted p) (rt : IsRoot p u)
    (size : Fintype.card V < 2^w) (k : ℝ) :
    let z := DynamicForest.assign a w (Fintype.card V) u k
    z.1.Valid p (access p D u) (Function.update f u k) ∧
    z.2 + potential p (access p D u) ≤ potential p D + (1+2*w) := by
  obtain ⟨valid,_,cost⟩ := ok.view h size u
  let e := a.view w (Fintype.card V) u
  let r := Rope.pack (Tree.leaf (u,k))
  have single : Path (access p D u) r.keys := by
    change Path _ [u]
    refine ⟨by simp,?_,?_⟩
    · intro v m x bad
      obtain rfl := Option.some.inj m
      rw [access,ite_eq_left (ReflTransGen.refl)] at bad
      exact h.no_return bad.1 bad.2
    · intro v m y bad
      obtain rfl := Option.some.inj m
      exact rt y (valid.pref.sub bad)
  have key : r.keys = [u] := rfl
  obtain ⟨stored,keep⟩ := Shelf.replace_spec e.store u k
  refine ⟨⟨ok.parent,?_,valid.pref⟩,cost⟩
  intro x
  by_cases hx : x = u
  · subst x
    exact ⟨r,by simp [key],stored,single,by simp [Weights,r]⟩
  obtain ⟨t,mem,entry⟩ := valid.paths x
  have off : u ∉ t.keys := by
    intro m
    have last := entry.path.endpoint m (fun y edge => rt y (valid.pref.sub edge))
    have reach := entry.path.before mem last
    rcases reach.cases_tail with eq|⟨v,vy,edge⟩
    · exact hx eq.symm
    rw [access,ite_eq_left ReflTransGen.refl] at edge
    exact h.no_return edge.1 edge.2
  have sep : ∀ y ∈ t.keys, y ∉ r.keys := by
    intro y m hy
    obtain rfl := List.mem_singleton.mp (key ▸ hy : y ∈ [u])
    exact off m
  refine ⟨t,mem,keep entry.holds sep,
    entry.path,?_⟩
  intro y my
  have ne : y.1 ≠ u := fun eq => off (eq ▸ List.mem_map_of_mem my)
  simpa [ne] using entry.weights y my

def weightedLink (a : Index V) (w n : ℕ) (u v : V) (k : ℝ) : Index V × ℕ :=
  let (b,i) := assign a w n u k
  let (c,j) := b.change w n (.link u v)
  (c,i+j)

theorem Index.Valid.weightedLink (ok : a.Valid p D f) (edge : Splice p q u v)
    (size : Fintype.card V < 2^w) (k : ℝ) :
    let z := DynamicForest.weightedLink a w (Fintype.card V) u v k
    let L := access p (access p D u) v
    z.1.Valid q L (Function.update f u k) ∧
    z.2 + potential q L ≤ potential p D + 2*(1+3*w) := by
  obtain ⟨b,i⟩ := ok.assign edge.before edge.root size k
  obtain ⟨c,j⟩ := b.link edge size
  refine ⟨c,?_⟩
  simp only [DynamicForest.weightedLink]
  omega

end GraphAlgorithms.DynamicForest
