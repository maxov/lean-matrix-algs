module
public import Algorithms.Foundations.Sequence.Indexed

/-! Produce the two fragments and their separate write logs in one descent.
Only the final roots need end markers. The two fragments can also be
used as inputs to further joins before committing the writes. -/
@[expose] public section
noncomputable section
namespace RAMLib.Sequence
variable {α : Type} {h k : ℕ}

open Guide Rope

structure Cut (α : Type) where
  left : Rope α
  right : Rope α
  first : Log α
  second : Log α

namespace Cut

def rebuild (z : Cut α) (l r : Rope α) (u v : Log α) : Cut α :=
  let (a,x) := link l z.left
  let (b,y) := link z.right r
  ⟨a,b,u ++ z.first ++ x,z.second ++ v ++ y⟩

def divide : {n : ℕ} → Tree α n → ℕ → Cut α
  | 0,t,i => if i = 0 then ⟨.empty,pack t,[],[]⟩ else ⟨pack t,.empty,[],[]⟩
  | _+1,t,i => match t.children with
    | .two a b =>
      if i ≤ a.count then (divide a i).rebuild .empty (pack b) [] []
      else (divide b (i-a.count)).rebuild (pack a) .empty [] []
    | .three a b c =>
      if i ≤ a.count then
        (divide a i).rebuild .empty (pack (.two b c)) [] (pair b c)
      else if i ≤ a.count+b.count then
        (divide b (i-a.count)).rebuild (pack a) (pack c) [] []
      else (divide c (i-(a.count+b.count))).rebuild (pack (.two a b)) .empty (pair a b) []

variable [DecidableEq α] {g : Guide α} {z : Cut α} {s : Split α}

structure Correct (g : Guide α) (z : Cut α) (s : Split α) : Prop where
  left : z.left = s.left
  right : z.right = s.right
  first : Installs g z.left z.first
  second : Installs g z.right z.second
  work : z.first.length+z.second.length ≤ 4*s.visits

def Spec (g : Guide α) (z : Cut α) (s : Split α) :=
  s.left.keys.Nodup → s.right.keys.Nodup → Correct g z s

theorem Spec.rebuild (ok : Spec g z s) {l r : Rope α} {u v : Log α}
    (hl : Installs g l u) (hr : Installs g r v) (le : u.length+v.length ≤ 4) :
    Spec g (z.rebuild l r u v) (s.rebuild l r) := by
  intro a b
  simp only [Split.rebuild,cat_keys] at a b
  have valid := ok (List.nodup_append.mp a).2.1 (List.nodup_append.mp b).1
  rw [← valid.left] at a
  rw [← valid.right] at b
  obtain ⟨eq₁,p,w₁⟩ := combine hl valid.first a
  obtain ⟨eq₂,q,w₂⟩ := combine valid.second hr b
  refine ⟨?_,?_,p,q,?_⟩
  · simpa only [Cut.rebuild,Split.rebuild,← valid.left] using eq₁
  · simpa only [Cut.rebuild,Split.rebuild,← valid.right] using eq₂
  · simp only [Cut.rebuild,Split.rebuild,← valid.left,← valid.right,List.length_append]
    have := valid.work
    omega

theorem divide_spec {t : Tree α h} (ht : Inner g t) (i : ℕ) :
    Spec g (divide t i) (t.divide i) := by
  have empty : Installs g .empty [] := Ready.keep (r := .empty) trivial
  induction h generalizing i with
  | zero =>
    rw [divide,Tree.divide]
    split
    · exact fun _ _ => ⟨rfl,rfl,empty,ht.keep,by simp⟩
    · exact fun _ _ => ⟨rfl,rfl,ht.keep,empty,by simp⟩
  | succ h ih =>
    rw [children] at ht
    rw [divide,Tree.divide]
    generalize t.children = br at ht ⊢
    cases br with
    | two a b =>
      obtain ⟨ha,hb,_⟩ := ht
      dsimp only
      split
      · exact (ih ha _).rebuild empty (l := .empty) (r := pack b) hb.keep (by simp)
      · exact (ih hb _).rebuild (l := pack a) ha.keep empty (by simp)
    | three a b c =>
      obtain ⟨ha,hb,hc,_⟩ := ht
      dsimp only
      split
      · exact (ih ha _).rebuild empty (r := pack (.two b c))
          (u := []) (v := pair b c) (build_two hb.keep hc.keep) (by simp [pair])
      split
      · exact (ih hb _).rebuild (l := pack a) (r := pack c) ha.keep hc.keep (by simp)
      · exact (ih hc _).rebuild (l := pack (.two a b))
          (u := pair a b) (build_two ha.keep hb.keep) empty (by simp [pair])

end Cut
end RAMLib.Sequence
