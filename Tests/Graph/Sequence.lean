import Algorithms.Foundations.Sequence.Table
import Mathlib.Tactic.NormNum

/-! Regression checks for dynamic path fragments in a shared table. -/
noncomputable section
namespace RAMLib.Sequence.Client
open Guide Rope

private def a := Tree.leaf (0, (4 : ℝ)) (α := ℕ)
private def b := Tree.leaf (1, (1 : ℝ)) (α := ℕ)
private def c := Tree.leaf (2, (1 : ℝ)) (α := ℕ)
private def path := pack (Tree.three a b c)
private def start : Guide ℕ := fun _ _ => none
private def table := run start (triple a b c ++ path.mark)

private theorem ready : Indexed table path := by
  have ok : Installs start path (triple a b c) :=
    build_three (Inner.keep (t := a) trivial) (Inner.keep (t := b) trivial)
      (Inner.keep (t := c) trivial)
  exact ok.close.done (by change ([0,1,2] : List ℕ).Nodup; decide)

private theorem values : (path.shift (-1)).items = [(0,3),(1,0),(2,0)] := by
  norm_num [Rope.shift_items,path,a,b,c,offset]

example : (path.shift (-1)).minimum? = some (1,0) := by
  norm_num [path,pack,Tree.three,Tree.best,a,b,c,Tree.leaf,Raw.best,lower,
    Rope.shift,Tree.shift,Raw.shift,offset,minimum?]

example : (seek table 2 0 2).index = 2 := by
  exact ((ready.shift (-1)).locate (xs := [(0,3),(1,0)]) (ys := []) (x := 2) (d := 0)
    (w := 2) values (by rw [values]; decide)).2

example (i : ℕ) (hi : i ≤ 3) :
    let r := path.shift (-1)
    let z := r.chop i
    let g := run table z.log
    Indexed g z.left ∧ Indexed g z.right ∧ z.left.count = i ∧
    z.left.items ++ z.right.items = [(0,3),(1,0),(2,0)] := by
  let r := path.shift (-1)
  have sz : r.items.length = 3 := by unfold r; rw [values]; rfl
  have nd : r.keys.Nodup := by
    rw [keys,show r.items = _ from values]
    decide
  obtain ⟨l,u,ok,_⟩ := chop_spec (ready.shift (-1)).ready nd
    (xs := r.items.take i) (ys := r.items.drop i) (i := i) (w := 2)
    (List.take_append_drop i r.items).symm (by simp [sz,hi]) (by rw [sz]; decide)
  have h := ok.done nd
  refine ⟨h.1,h.2,?_,?_⟩
  · change (r.chop i).left.count = i
    rw [← Rope.length,l,List.length_take,sz,min_eq_left hi]
  · change (r.chop i).left.items ++ (r.chop i).right.items = _
    rw [l,u,List.take_append_drop]
    exact values

end RAMLib.Sequence.Client
