module
public import Algorithms.Foundations.Sequence.Guide

/-! Sequential parent-table writes. Each newly constructed branch emits
one write per child. The frame lemma lets a forest share one table. -/
@[expose] public section
noncomputable section
namespace RAMLib.Sequence
variable {α : Type} {h k : ℕ}

structure Write (α : Type) where
  level : ℕ
  key : α
  parent : Option (α × ℕ)

abbrev Log (α : Type) := List (Write α)

namespace Guide

variable {g g' : Guide α} {t : Tree α h}

theorem Inner.frame (ok : Inner g t)
    (same : ∀ n < h, ∀ x ∈ t.keys, g' n x = g n x) : Inner g' t := by
  induction h with
  | zero => obtain ⟨t,ok⟩ := t; cases t; trivial
  | succ h ih =>
    rw [children] at ok ⊢
    rw [Tree.keys,← t.children_items] at same
    generalize t.children = br at same ok ⊢
    cases br with
    | two a b =>
      obtain ⟨ha,hb,ea,eb⟩ := ok
      simp only [Branch.items,List.map_append,List.mem_append] at same
      exact ⟨ih ha fun n hn x hx => same n (by omega) x (.inl hx),
        ih hb fun n hn x hx => same n (by omega) x (.inr hx),
        (same h (by omega) _ (.inl a.key_mem)).trans ea,
        (same h (by omega) _ (.inr b.key_mem)).trans eb⟩
    | three a b c =>
      obtain ⟨ha,hb,hc,ea,eb,ec⟩ := ok
      simp only [Branch.items,List.map_append,List.mem_append] at same
      exact ⟨ih ha fun n hn x hx => same n (by omega) x (.inl hx),
        ih hb fun n hn x hx => same n (by omega) x (.inr (.inl hx)),
        ih hc fun n hn x hx => same n (by omega) x (.inr (.inr hx)),
        (same h (by omega) _ (.inl a.key_mem)).trans ea,
        (same h (by omega) _ (.inr (.inl b.key_mem))).trans eb,
        (same h (by omega) _ (.inr (.inr c.key_mem))).trans ec⟩

def Within (ws : Log α) (xs : List α) := ∀ w ∈ ws, w.key ∈ xs

theorem Within.append {u v : Log α} {xs ys : List α} (p : Within u xs) (q : Within v ys) :
    Within (u++v) (xs++ys) := by
  intro w hw
  exact List.mem_append.mpr ((List.mem_append.mp hw).imp (p w) (q w))

variable [DecidableEq α]

def put (g : Guide α) (w : Write α) : Guide α :=
  fun n x => if n = w.level ∧ x = w.key then w.parent else g n x

def run (g : Guide α) (ws : Log α) : Guide α := ws.foldl put g

@[simp] theorem run_nil (g : Guide α) : run g [] = g := rfl
@[simp] theorem run_append (g : Guide α) (u v : Log α) :
    run g (u ++ v) = run (run g u) v := List.foldl_append

theorem Within.outside {ws : Log α} {xs : List α} (inside : Within ws xs)
    {x : α} (hx : x ∉ xs) (g : Guide α) (n : ℕ) : run g ws n x = g n x := by
  induction ws generalizing g with
  | nil => rfl
  | cons w ws ih =>
    have ne : x ≠ w.key := fun eq => hx (eq.symm ▸ inside w (by simp))
    change run (put g w) ws n x = _
    rw [ih (fun a ha => inside a (.tail _ ha))]
    simp [put,ne]

theorem Inner.preserve (ok : Inner g t) {ws : Log α} {xs : List α}
    (inside : Within ws xs) (sep : ∀ x ∈ t.keys, x ∉ xs) : Inner (run g ws) t :=
  ok.frame fun n _ x hx => inside.outside (sep x hx) g n

theorem Inner.put (ok : Inner g t) (x : α) (p : Option (α × ℕ)) :
    Inner (put g ⟨h,x,p⟩) t :=
  ok.frame fun n hn _ _ => by simp [Guide.put,hn.ne]

def pair (a b : Tree α h) : Log α :=
  let p := (Tree.two a b).key
  [⟨h,a.key,some (p,0)⟩,⟨h,b.key,some (p,a.count)⟩]

def triple (a b c : Tree α h) : Log α :=
  let p := (Tree.three a b c).key
  [⟨h,a.key,some (p,0)⟩,⟨h,b.key,some (p,a.count)⟩,⟨h,c.key,some (p,a.count+b.count)⟩]

theorem two {a b : Tree α h} (ha : Inner g a) (hb : Inner g b) (ne : a.key ≠ b.key) :
    Inner (run g (pair a b)) (.two a b) := by
  refine ⟨(ha.put _ _).put _ _,(hb.put _ _).put _ _,?_,?_⟩
  · change run g (pair a b) h a.key = some ((Tree.two a b).key,0)
    simp [run,pair,put,ne]
  · change run g (pair a b) h b.key = some ((Tree.two a b).key,a.count)
    simp [run,pair,put]

theorem three {a b c : Tree α h} (ha : Inner g a) (hb : Inner g b) (hc : Inner g c)
    (ab : a.key ≠ b.key) (ac : a.key ≠ c.key) (bc : b.key ≠ c.key) :
    Inner (run g (triple a b c)) (.three a b c) := by
  refine ⟨((ha.put _ _).put _ _).put _ _,((hb.put _ _).put _ _).put _ _,
    ((hc.put _ _).put _ _).put _ _,?_,?_,?_⟩
  · change run g (triple a b c) h a.key = some ((Tree.three a b c).key,0)
    simp [run,triple,put,ab,ac]
  · change run g (triple a b c) h b.key = some ((Tree.three a b c).key,a.count)
    simp [run,triple,put,bc]
  · change run g (triple a b c) h c.key = some ((Tree.three a b c).key,a.count+b.count)
    simp [run,triple,put]

end Guide
end RAMLib.Sequence
