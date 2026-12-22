import Algorithms.Foundations.Sequence.Adjust
import Algorithms.Graph.DynamicForest.Theory.Expose

/-! Represent the edges of the exposed path by their child endpoints.
The prefix before the last vertex contains exactly those endpoints. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest
open Finset Relation Classical
variable {V : Type} {p : V → V → Prop} {s t u v x y : V}
  {D L : V → V → Prop} {xs ys zs : List V}

open RAMLib.Sequence

def OnPath (p : V → V → Prop) (s x : V) := Above p s x ∧ ¬IsRoot p x

theorem chain_complete (c : xs.IsChain p) (start : xs.head? = some s)
    (last : xs.getLast? = some t) (rt : IsRoot p t) (h : Rooted p) (r : Above p s x) :
    x ∈ xs := by
  induction xs generalizing s with
  | nil => simp at start
  | cons u xs ih =>
    obtain rfl := Option.some.inj start
    rcases r.cases_head with rfl|⟨v,e,rest⟩
    · simp
    cases xs with
    | nil =>
      have eq : u = t := Option.some.inj last
      exact (rt v (eq ▸ e)).elim
    | cons y ys =>
      obtain rfl := h.unique e c.rel
      have last' : (v :: ys).getLast? = some t := by simpa using last
      exact List.mem_cons_of_mem _ (ih c.tail rfl last' rest)

theorem chain_prefix (c : (xs ++ [t]).IsChain p) (start : (xs ++ [t]).head? = some s)
    (rt : IsRoot p t) (h : Rooted p) (nd : (xs ++ [t]).Nodup) :
    x ∈ xs ↔ OnPath p s x := by
  have reach (y) (m : y ∈ xs ++ [t]) : Above p s y := by
    generalize xs ++ [t] = l at c start m
    cases l with
    | nil => simp at start
    | cons a l =>
      obtain rfl := Option.some.inj start
      exact chain_above c m
  constructor
  · intro m
    have sx := reach x (List.mem_append_left _ m)
    refine ⟨sx,fun root => ?_⟩
    have st := reach t (by simp)
    have ne := (List.nodup_append.mp nd).2.2 _ m t (by simp)
    rcases ReflTransGen.total_of_right_unique h.unique sx st with r|r
    · rcases r.cases_head with eq|⟨v,e,_⟩
      · exact ne eq
      exact root v e
    rcases r.cases_head with eq|⟨v,e,_⟩
    · exact ne eq.symm
    exact rt v e
  · rintro ⟨sx,nr⟩
    rcases List.mem_append.mp (chain_complete c start (by simp : (xs ++ [t]).getLast? = some t)
      rt h sx) with m|m
    · exact m
    obtain rfl := List.mem_singleton.mp m
    exact (nr rt).elim

def adjustPath (a : Exposure V) (δ : Option (V × ℝ) → ℝ) :=
  a.store.adjust a.path (a.path.count - 1) δ

def shifted (p : V → V → Prop) (s : V) (f : V → ℝ) (d : ℝ) (x : V) :=
  if OnPath p s x then f x + d else f x

def Bottleneck (p : V → V → Prop) (s : V) (f : V → ℝ) : Option (V × ℝ) → Prop
  | none => ∀ x, ¬ OnPath p s x
  | some (x,d) => OnPath p s x ∧ f x = d ∧ ∀ y, OnPath p s y → d ≤ f y

variable {f : V → ℝ} {a : Exposure V} {n : ℕ}

theorem best_iff_path {q : List (V × ℝ)} {m : Option (V × ℝ)}
    (best : Best m q) (keys : ∀ x, x ∈ q.map Prod.fst ↔ OnPath p s x)
    (values : ∀ x ∈ q, x.2 = f x.1) : Bottleneck p s f m := by
  cases m with
  | none =>
    intro x hx
    have := (keys x).mpr hx
    change q = [] at best
    simp [best] at this
  | some pair =>
    change Minimum pair q at best
    refine ⟨(keys _).mp (List.mem_map_of_mem best.mem),(values _ best.mem).symm,?_⟩
    intro y m
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ((keys _).mpr m)
    rw [← values v hv]
    exact best.le v hv


theorem Accessed.edges (ok : Accessed p D f s a n) (h : Rooted p) (d : Preferred p D) :
    ∃ q t, a.path.items = q ++ [(t,f t)] ∧ IsRoot p t ∧
      ∀ x, x ∈ q.map Prod.fst ↔ OnPath p s x := by
  obtain ⟨t,last,rt⟩ := ok.root
  have endAt := a.path.last_spec.trans last
  rw [Rope.keys,List.getLast?_map] at endAt
  obtain ⟨⟨u,b⟩,m,rfl⟩ := Option.map_eq_some_iff.mp endAt
  have val : b = f u := ok.record.weights _ (List.mem_of_getLast? m)
  subst b
  obtain ⟨q,eq⟩ := List.getLast?_eq_some_iff.mp m
  refine ⟨q,u,eq,rt,?_⟩
  have keys : a.path.keys = q.map Prod.fst ++ [u] := by simp [Rope.keys,eq]
  have pref := d.expose h s
  have chain : a.path.keys.IsChain p := ok.record.path.chain.imp pref.sub
  have start := ok.start
  have nd := ok.record.path.nodup pref h
  rw [keys] at chain start nd
  exact fun _ => chain_prefix chain start rt h nd

variable [Fintype V] {w : ℕ}

theorem Accessed.adjust (ok : Accessed p D f s a n) (h : Rooted p) (d : Preferred p D)
    (size : Fintype.card V < 2^w) (δ : Option (V × ℝ) → ℝ) :
    let z := adjustPath a δ
    let g := shifted p s f (δ z.before)
    Bottleneck p s f z.before ∧ Bottleneck p s g z.after ∧
    Covers z.store (access p D s) g ∧ Record z.store (access p D s) g z.path ∧
    z.path.keys = a.path.keys := by
  obtain ⟨q,t,eq,rt,keys⟩ := ok.edges h d
  have pref := d.expose h s
  have pos : a.path.count - 1 = q.length := by rw [← Rope.length,eq]; simp
  have ready := ok.record
  obtain ⟨before,after,items,same,store,keep⟩ := Shelf.adjust_spec ready.holds
    (ready.path.nodup pref h) eq pos (ready.fit pref h size) δ
  let z := adjustPath a δ
  let b := δ z.before
  let g := shifted p s f b
  change z.path.items = q.map (offset b) ++ [(t,f t)] at items
  change z.path.keys = a.path.keys at same
  have old : ∀ x ∈ q, x.2 = f x.1 :=
    fun x m => ready.weights x (eq.symm ▸ List.mem_append_left _ m)
  have values : ∀ x ∈ q.map (offset b), x.2 = g x.1 := by
    intro x m
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
    have mem := (keys _).mp (List.mem_map_of_mem hy)
    simp [offset,g,shifted,mem,old _ hy]
  have newKeys : ∀ x, x ∈ (q.map (offset b)).map Prod.fst ↔ OnPath p s x := by
    rw [List.map_map]
    exact keys
  have record : Record z.store (access p D s) g z.path := by
    refine ⟨store,same.symm ▸ ready.path,?_⟩
    intro x m
    rw [items] at m
    rcases List.mem_append.mp m with a|a
    · exact values x a
    obtain rfl := List.mem_singleton.mp a
    have off : ¬ OnPath p s t := fun hit => hit.2 rt
    simp [g,shifted,off]
  refine ⟨best_iff_path before keys old,best_iff_path after newKeys values,?_,record,same⟩
  intro x
  by_cases m : x ∈ a.path.keys
  · exact ⟨z.path,same.symm ▸ m,record⟩
  obtain ⟨r,mem,other⟩ := ok.covers x
  have sep : ∀ y ∈ r.keys, y ∉ a.path.keys :=
    fun _ yr ya => m (other.eq ready pref h size yr ya ▸ mem)
  refine ⟨r,mem,keep other.holds sep,other.path,?_⟩
  intro y my
  have off : ¬OnPath p s y.1 := by
    intro hit
    apply sep y.1 (List.mem_map_of_mem my)
    rw [Rope.keys,eq,List.map_append]
    exact List.mem_append_left _ ((keys _).mpr hit)
  exact (other.weights y my).trans (by simp [shifted,off])

end GraphAlgorithms.DynamicForest
