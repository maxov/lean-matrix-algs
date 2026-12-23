/-
  Amplification of the cut-family construction. Tagging repeated families
  keeps their levels and weights distinct even when they share a cut.
  The combined constraints imply those of every component.
-/
import Applications.Cut.Uniform.SparseTests.Theory.Layout
import Applications.Cut.Uniform.Routing.Theory.Basic

noncomputable section
namespace UniformCut.UnionTests
open SparseTests Sides CutCertificate

variable {V E I J L M : Type} {vs : List V} {es : List E}
  {src dst : E → V} {u : E → ℝ} {K : ℝ}

def join (xs : List I) (ys : List J) : List (I ⊕ J) :=
  xs.map Sum.inl ++ ys.map Sum.inr

@[simp] theorem length (xs : List I) (ys : List J) :
    (join xs ys).length = xs.length + ys.length := by simp [join]

theorem nodup {xs : List I} {ys : List J} (hx : xs.Nodup) (hy : ys.Nodup) :
    (join xs ys).Nodup := by
  refine List.nodup_append.mpr ⟨hx.map Sum.inl_injective,hy.map Sum.inr_injective,?_⟩
  intro x h y h' eq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h'
  cases eq

theorem all_mem {xs : List I} {ys : List J}
    (hx : ∀ x, x ∈ xs) (hy : ∀ y, y ∈ ys) (z : I ⊕ J) : z ∈ join xs ys := by
  cases z with
  | inl x => exact List.mem_append_left _ (List.mem_map.mpr ⟨_,hx x,rfl⟩)
  | inr y => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,hy y,rfl⟩)

def owner (a : L → V → Option I) (b : M → V → Option J) : L ⊕ M → V → Option (I ⊕ J)
  | .inl l, v => (a l v).map Sum.inl
  | .inr m, v => (b m v).map Sum.inr

variable {xs : List I} {ys : List J} {ls : List L} {ms : List M}
  {X : I → Side ℝ vs} {Y : J → Side ℝ vs}
  {a : L → V → Option I} {b : M → V → Option J}

theorem layout (x : Layout vs xs X ls a) (y : Layout vs ys Y ms b) :
    Layout vs (join xs ys) (Sum.elim X Y) (join ls ms) (owner a b) := by
  obtain ⟨lx,hx⟩ := x.parts
  obtain ⟨ly,hy⟩ := y.parts
  refine ⟨nodup x.ndI y.ndI,all_mem x.allI y.allI,nodup x.ndL y.ndL,all_mem x.allL y.allL,
    Sum.map lx ly,?_⟩
  intro l v i
  cases l with
  | inl k =>
    cases i with
    | inl j => simpa [owner, Option.map_eq_some_iff] using hx k v j
    | inr j => simp [owner,Option.map_eq_some_iff]
  | inr k =>
    cases i with
    | inl j => simp [owner,Option.map_eq_some_iff]
    | inr j => simpa [owner, Option.map_eq_some_iff] using hy k v j

variable [DecidableEq V]

theorem routes (h : Routing.Routes vs es u src dst X K ∨ Routing.Routes vs es u src dst Y K) :
    Routing.Routes vs es u src dst (Sum.elim X Y) K := by
  intro d zero checks
  rcases h with a | b
  · exact a d zero (fun i => checks (.inl i))
  · exact b d zero (fun i => checks (.inr i))

theorem covers (Z : Side ℝ vs)
    (h : Covers vs (Start.cut vs es u src dst Z) (fun i => Start.cut vs es u src dst (X i)) K ∨
      Covers vs (Start.cut vs es u src dst Z) (fun j => Start.cut vs es u src dst (Y j)) K) :
    Covers vs (Start.cut vs es u src dst Z)
      (fun k => Start.cut vs es u src dst (Sum.elim X Y k)) K := by
  intro d zero
  rcases h with a | b
  · obtain ⟨i,hi⟩ := a d zero
    exact ⟨.inl i,hi⟩
  · obtain ⟨j,hj⟩ := b d zero
    exact ⟨.inr j,hj⟩

/-- Package the index types so different runs may give different layouts. -/
structure Family (vs : List V) where
  Index : Type
  Level : Type
  cuts : List Index
  test : Index → Side ℝ vs
  levels : List Level
  parts : Level → V → Option Index
  ok : Layout vs cuts test levels parts

def empty (vs : List V) : Family vs :=
  ⟨Empty,Empty,[],Empty.elim,[],Empty.elim,
    ⟨by simp,fun i => i.elim,by simp,fun l => l.elim,Empty.elim,fun l => l.elim⟩⟩

def combine (x y : Family vs) : Family vs :=
  ⟨_,_,_,_,_,_,layout x.ok y.ok⟩

def union (fs : List (Family vs)) : Family vs := fs.foldr combine (empty vs)

omit [DecidableEq V] in
theorem level_count (fs : List (Family vs)) :
    (union fs).levels.length = (fs.map (fun f => f.levels.length)).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change (join f.levels (union fs).levels).length = _
    rw [length,ih,List.map_cons,List.sum_cons]

omit [DecidableEq V] in
theorem level_bound (fs : List (Family vs)) (r : ℕ)
    (small : ∀ f ∈ fs, f.levels.length ≤ r) :
    (union fs).levels.length ≤ fs.length * r := by
  rw [level_count]
  induction fs with
  | nil => simp
  | cons f fs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun g hg => small g (List.mem_cons_of_mem _ hg)))
      (small f (List.mem_cons_self ..))

omit [DecidableEq V] in
theorem nonempty (fs : List (Family vs)) (good : ∃ f ∈ fs, f.cuts ≠ []) :
    (union fs).cuts ≠ [] := by
  induction fs with
  | nil => simp at good
  | cons f fs ih =>
    obtain ⟨g,hg,r⟩ := good
    change join f.cuts (union fs).cuts ≠ []
    apply List.length_pos_iff.mp
    rw [length]
    rcases List.mem_cons.mp hg with rfl | mem
    · exact Nat.add_pos_left (List.length_pos_iff.mpr r) _
    · exact Nat.add_pos_right _ (List.length_pos_iff.mpr (ih ⟨g,mem,r⟩))

/-- One successful run in a finite sequence suffices. All other families
    may be arbitrary well-formed layouts, including empty ones. -/
theorem one_good (fs : List (Family vs))
    (good : ∃ f ∈ fs, Routing.Routes vs es u src dst f.test K) :
    Routing.Routes vs es u src dst (union fs).test K := by
  induction fs with
  | nil => simp at good
  | cons f fs ih =>
    obtain ⟨g,hg,r⟩ := good
    change Routing.Routes vs es u src dst (Sum.elim f.test (union fs).test) K
    apply routes
    rcases List.mem_cons.mp hg with rfl | mem
    · exact .inl r
    · exact .inr (ih ⟨g,mem,r⟩)

theorem one_cover (fs : List (Family vs)) (Z : Side ℝ vs)
    (good : ∃ f ∈ fs, Covers vs (Start.cut vs es u src dst Z)
      (fun i => Start.cut vs es u src dst (f.test i)) K) :
    Covers vs (Start.cut vs es u src dst Z)
      (fun i => Start.cut vs es u src dst ((union fs).test i)) K := by
  induction fs with
  | nil => simp at good
  | cons f fs ih =>
    obtain ⟨g,hg,r⟩ := good
    apply covers (X := f.test) (Y := (union fs).test)
    rcases List.mem_cons.mp hg with rfl | mem
    · exact .inl r
    · exact .inr (ih ⟨g,mem,r⟩)

end UniformCut.UnionTests
