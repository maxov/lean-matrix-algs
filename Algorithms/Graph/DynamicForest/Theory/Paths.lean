import Algorithms.Graph.DynamicForest.Theory.Events

/-! Maximal preferred paths are stored in child-to-parent order. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest
open Finset Relation Classical
variable {V : Type} {p : V → V → Prop} {s t u v x y : V}
  {D L : V → V → Prop} {xs ys zs : List V}


structure Path (D : V → V → Prop) (xs : List V) : Prop where
  chain : xs.IsChain D
  bottom : ∀ ⦃v⦄, xs.head? = some v → ∀ x, ¬D x v
  top : ∀ ⦃u⦄, xs.getLast? = some u → ∀ y, ¬D u y

theorem Path.nil (D : V → V → Prop) : Path D [] :=
  ⟨by simp,by simp,by simp⟩

theorem Path.nodup (a : Path D xs) (d : Preferred p D) (h : Rooted p) : xs.Nodup := by
  obtain ⟨f,lt⟩ := h.height
  let R := fun u v => f v < f u
  have : Trans R R R := ⟨fun r s => Nat.lt_trans s r⟩
  have c : xs.IsChain R := a.chain.imp fun _ _ e => lt (d.sub e)
  apply c.pairwise.imp (S := Ne)
  rintro a b i rfl
  exact Nat.lt_irrefl _ i

theorem Path.before (a : Path D xs) (xmem : x ∈ xs) (last : xs.getLast? = some t) :
    Above D x t := by
  obtain ⟨zs,rfl⟩ := List.getLast?_eq_some_iff.mp last
  have : Trans (Above D) (Above D) (Above D) := ⟨ReflTransGen.trans⟩
  have c : (zs ++ [t]).IsChain (Above D) := a.chain.imp fun _ _ e => .single e
  rcases List.mem_append.mp xmem with hm|hm
  · exact (List.pairwise_append.mp c.pairwise).2.2 x hm _ (by simp)
  obtain rfl := List.mem_singleton.mp hm
  exact .refl

theorem chain_above (c : (v :: xs).IsChain D) (hm : t ∈ v :: xs) : Above D v t := by
  have : Trans (Above D) (Above D) (Above D) := ⟨ReflTransGen.trans⟩
  have r : (v :: xs).IsChain (Above D) := c.imp fun _ _ e => .single e
  rcases List.mem_cons.mp hm with rfl|mem
  · exact .refl
  exact (List.pairwise_cons.mp r.pairwise).1 _ mem

theorem Preferred.lift (d : Preferred p D) (r : Above D u v) : Above p u v := by
  induction r with
  | refl => exact .refl
  | tail _ a ih => exact ih.tail (d.sub a)

theorem chain_map (c : xs.IsChain D) (keep : ∀ a, ∀ b ∈ xs.tail, D a b → L a b) :
    xs.IsChain L := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨first,rest⟩ := List.isChain_cons.mp c
    exact List.IsChain.cons (ih rest fun u v m => keep u v (List.mem_of_mem_tail m))
      fun b hb => keep _ _ (List.mem_of_mem_head? hb) (first b hb)

/-- Replace the preferred child of one vertex by the last vertex of
a path, or clear the preference if the path is empty. -/
def patch (D : V → V → Prop) (v : V) (zs : List V) (x y : V) :=
  if y = v then zs.getLast? = some x else D x y

theorem Preferred.patch (d : Preferred p D) (v : V)
    (parent : ∀ ⦃x⦄, zs.getLast? = some x → p x v) :
    Preferred p (DynamicForest.patch D v zs) := by
  constructor
  · intro x y e
    unfold DynamicForest.patch at e
    split at e
    next eq => subst y; exact parent e
    exact d.sub e
  · intro x y t a b
    by_cases eq : t = v
    · simp only [DynamicForest.patch,ite_eq_left eq] at a b
      exact Option.some.inj (a.symm.trans b)
    simp only [DynamicForest.patch,ite_eq_right eq] at a b
    exact d.single a b

theorem patch_keep (avoid : v ∉ xs.tail) (c : xs.IsChain D) :
    xs.IsChain (patch D v zs) :=
  chain_map c fun _ y m e => by
    have ne : y ≠ v := fun eq => avoid (eq ▸ m)
    simp [patch,ne,e]

theorem Path.unchanged (a : Path D xs) (skip : v ∉ xs)
    (sep : ∀ x ∈ xs, x ∉ zs) : Path (patch D v zs) xs := by
  refine ⟨patch_keep (fun m => skip (List.mem_of_mem_tail m)) a.chain,?_,?_⟩
  · intro u hm x
    have ne : u ≠ v := fun eq => skip (eq ▸ List.mem_of_mem_head? hm)
    simp [patch,ne,a.bottom hm x]
  · intro t hm y e
    unfold patch at e
    split at e
    · exact sep t (List.mem_of_getLast? hm) (List.mem_of_getLast? e)
    exact a.top hm y e


theorem Path.detach (a : Path D (xs ++ v::ys)) (d : Preferred p D) (h : Rooted p)
    (sep : ∀ x ∈ xs, x ∉ zs) : Path (patch D v zs) xs := by
  obtain ⟨left,_,edge⟩ := List.isChain_append.mp a.chain
  have skip : v ∉ xs := fun m =>
    (List.nodup_append.mp (a.nodup d h)).2.2 v m v (by simp) rfl
  refine ⟨patch_keep (fun m => skip (List.mem_of_mem_tail m)) left,?_,?_⟩
  · intro u hm x
    have ne : u ≠ v := fun eq => skip (eq ▸ List.mem_of_mem_head? hm)
    have b := a.bottom (v := u) (by simp [List.head?_append,hm]) x
    simp [patch,ne,b]
  · intro t hm y e
    unfold patch at e
    split at e
    · exact sep t (List.mem_of_getLast? hm) (List.mem_of_getLast? e)
    next ne => exact ne (h.unique (d.sub e) (d.sub (edge t hm v (by simp))))

theorem Path.attach (a : Path D (xs ++ v::ys)) (d : Preferred p D) (h : Rooted p)
    (b : Path D zs) (sep : ∀ x ∈ v::ys, x ∉ zs) :
    Path (patch D v zs) (zs ++ v::ys) := by
  obtain ⟨_,right,_⟩ := List.isChain_append.mp a.chain
  have skip := sep v (by simp)
  have nd := (List.nodup_append.mp (a.nodup d h)).2.1
  refine ⟨List.IsChain.append (patch_keep (fun m => skip (List.mem_of_mem_tail m)) b.chain)
    (patch_keep (List.nodup_cons.mp nd).1 right) ?_,?_,?_⟩
  · intro x hx y hy
    have eq : v = y := Option.some.inj hy
    subst y
    simpa [patch] using hx
  · intro u hm x
    rw [List.head?_append] at hm
    cases e : zs.head? with
    | none =>
      have z : zs = [] := List.head?_eq_none_iff.mp e
      simp [z] at hm
      simp [patch,z,hm]
    | some y =>
      have eq : y = u := by simpa [e] using hm
      subst y
      have ne : u ≠ v := fun eq => skip (eq ▸ List.mem_of_mem_head? e)
      simp [patch,ne,b.bottom e x]
  · intro t hm y e
    have last : (v::ys).getLast? = some t := by simpa using hm
    unfold patch at e
    split at e
    · exact sep t (List.mem_of_getLast? last) (List.mem_of_getLast? e)
    exact a.top (by simpa using last) y e

end GraphAlgorithms.DynamicForest
