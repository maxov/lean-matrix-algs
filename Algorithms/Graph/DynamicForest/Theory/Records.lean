import Algorithms.Foundations.Sequence.Boundary
import Algorithms.Graph.DynamicForest.Theory.Paths

/-! A shared parent table and root records for preferred paths. A
record stores the weight of each vertex's outgoing edge, with a
placeholder at a root. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest
open Finset Relation Classical
variable {V : Type} {p : V → V → Prop} {s t u v x y : V}
  {D L : V → V → Prop} {xs ys zs : List V}

open RAMLib.Sequence
variable {shelf : Shelf V} {r l a : Rope V} {f : V → ℝ} {w : ℕ}

def Weights (f : V → ℝ) (r : Rope V) :=
  ∀ x ∈ r.items, x.2 = f x.1

structure Record (shelf : Shelf V) (D : V → V → Prop) (f : V → ℝ) (r : Rope V) : Prop where
  holds : shelf.Holds r
  path : Path D r.keys
  weights : Weights f r

def Covers (shelf : Shelf V) (D : V → V → Prop) (f : V → ℝ) :=
  ∀ x, ∃ r, x ∈ r.keys ∧ Record shelf D f r

theorem Record.empty (shelf : Shelf V) (D : V → V → Prop) (f : V → ℝ) :
    Record shelf D f .empty :=
  ⟨.empty shelf,.nil D,by simp [Weights]⟩

theorem Path.endpoint (a : Path D xs) (mem : x ∈ xs) (top : ∀ y, ¬D x y) :
    xs.getLast? = some x := by
  obtain ⟨ls,rs,rfl⟩ := List.append_of_mem mem
  cases rs with
  | nil => simp
  | cons y rs => exact (top y (List.isChain_append.mp a.chain).2.1.rel).elim

variable [Fintype V]


theorem fit_of_keys {xs : List (V × ℝ)} (size : Fintype.card V < 2^w)
    (nd : (xs.map Prod.fst).Nodup) : xs.length < 2^w := by
  simpa using nd.length_le_card.trans_lt size

theorem Record.fit (ok : Record shelf D f r) (d : Preferred p D) (h : Rooted p)
    (size : Fintype.card V < 2^w) : r.items.length < 2^w :=
  fit_of_keys size (ok.path.nodup d h)

theorem Record.eq (ok : Record shelf D f r) (other : Record shelf D f l)
    (d : Preferred p D) (h : Rooted p) (size : Fintype.card V < 2^w)
    (m : x ∈ r.keys) (n : x ∈ l.keys) : r = l :=
  (ok.holds.fetch_mem m (ok.fit d h size)).symm.trans
    (other.holds.fetch_mem n (other.fit d h size))

theorem Covers.find (c : Covers shelf D f) (v : V) (d : Preferred p D) (h : Rooted p)
    (size : Fintype.card V < 2^w) :
    let (r,i) := shelf.fetch w v
    Record shelf D f r ∧ ∃ xs ys, r.items = xs ++ (v,f v)::ys ∧ i = xs.length := by
  obtain ⟨r,m,ok⟩ := c v
  obtain ⟨⟨v,a⟩,mem,rfl⟩ := List.mem_map.mp m
  obtain ⟨xs,ys,e⟩ := List.append_of_mem mem
  have val : a = f v := ok.weights _ mem
  subst a
  rw [ok.holds.fetch_at e (ok.fit d h size)]
  exact ⟨ok,xs,ys,e,rfl⟩

theorem Covers.last (c : Covers shelf D f) (d : Preferred p D) (h : Rooted p)
    (size : Fintype.card V < 2^w) (top : ∀ y, ¬D u y) :
    let r := (shelf.fetch w u).1
    Record shelf D f r ∧ r.keys.getLast? = some u := by
  obtain ⟨ok,xs,ys,e,_⟩ := c.find u d h size
  exact ⟨ok,ok.path.endpoint (by simp [Rope.keys,e]) top⟩

end GraphAlgorithms.DynamicForest
