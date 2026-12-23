module
import Algorithms.Structures.Sequence.PathSplit

/-! Construct a ternary branch from three singleton records and an
empty parent table. The tied minimum must retain the leftmost key. -/
noncomputable section
namespace RAMLib.Algebraic.PathNode.Tests
open RAMLib.Sequence Cslib.GenericRAM PathLookup

private def a := arena 2 (Function.Embedding.refl (Fin 3))
private def g : Guide (Fin 3) := fun _ _ => none
private def leaf (i : Fin 3) := Tree.leaf (i,(0 : ℝ))

private def initial : Machine :=
  ⟨fun i => .inl (match i.val with
    | 1 => 1
    | 2 => 6
    | 3 | 20 => 37
    | 4 => 39
    | 5 => 41
    | 12 | 22 => 49
    | _ => 0),
   fun j => if j < 18 then
      (match j%6 with
        | 0 | 1 => .inr 0
        | 2 => .inl 1
        | _ => .inl 0)
     else .inl 0⟩

private theorem ar : Arena 14 2 a := arena_fit _ (by decide) (by decide)

private theorem init : Start 14 2 a g initial := by
  have zero (j : ℕ) (hj : a.start ≤ j) : initial.mem j = .inl 0 := by
    change 37 ≤ j at hj
    simp [initial,show ¬ j < 18 by omega]
  refine ⟨ar.toSpace,⟨rfl,rfl,rfl,rfl⟩,rfl,
    ⟨a.range (room_of_space ar.toSpace),?_,?_⟩⟩
  · intro n _ k
    exact zero (a.addr n k) (Nat.le_add_right _ _)
  · intro n _ k
    exact zero (a.addr n k+1) (Nat.le_succ_of_le (Nat.le_add_right _ _))

private theorem ready (i : Fin 3) : Present a g initial (leaf i) := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl|rfl|rfl <;>
    exact ⟨⟨⟨0,trivial,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,trivial⟩,trivial⟩

example : ∃ t, Exec (M := Algebraic.real) 14 ternary initial t 130 ∧
    t.mem 18 = .inr 0 ∧ t.mem 20 = .inl 3 ∧ t.mem 23 = .inl 41 ∧
    t.mem 41 = .inl 43 ∧ t.mem 42 = .inl 2 := by
  obtain ⟨t,run,done⟩ := ternary_spec init ar rfl rfl rfl rfl (ready 0) (ready 1) (ready 2)
    (by change ([0,1,2] : List (Fin 3)).Nodup; decide) (by change 3 < 2^2; decide)
  let x := Tree.three (leaf 0) (leaf 1) (leaf 2)
  have key : x.key = 0 := by
    simp [x,leaf,Tree.key,Tree.best,Tree.three,Tree.leaf,Raw.best,lower]
  obtain ⟨d,_,cells⟩ := done.lives.1
  change Record.Packed t (slot a 1 x.key) _ at cells
  rw [key] at cells
  have ptr := done.table.ptr 0 (by decide) 2
  have off := done.table.off 0 (by decide) 2
  have link : g.run (Guide.triple (leaf 0) (leaf 1) (leaf 2) ++ (Rope.pack x).mark) 0 2 =
      some (x.key,2) := by rfl
  rw [link,key] at ptr off
  have best : x.val.best.2 = 0 := by
    simp [x,leaf,Tree.three,Tree.best,Tree.leaf,Raw.best,lower]
  exact ⟨t,run,cells.1.trans (congrArg Sum.inr best),cells.2.2.1,cells.2.2.2.2.2.1,ptr,off⟩


/-- The first two leaves become one binary subtree. Joining the third
leaf descends one level on the right and returns a ternary root.
Splitting at rank two must clear the third leaf’s parent and offset. -/
example : ∃ u : Machine, Exec (M := Algebraic.real) 14 pair initial u 99 ∧
    ∃ s t : Spine.State, s.mem = u.mem ∧
      ExecWithin (M := Algebraic.real) 14 Spine.joinTrees s t 550 ∧
      t.regs 15 = .inl 43 ∧ t.mem 41 = .inl 43 ∧ t.mem 42 = .inl 2 ∧
      ∃ v, ExecWithin (M := Algebraic.real) 14 PathCut.splitPath (t.set 34 (.inl 2)) v 3204 ∧
        v.regs 36 = .inl 41 ∧ v.mem 41 = .inl 0 ∧ v.mem 42 = .inl 0 := by
  have bank : Bank 14 2 a g initial := ⟨init,ar,rfl⟩
  obtain ⟨u,f,e,out⟩ := pair_spec bank rfl rfl (ready 0) (ready 1)
    (by change ([0,1] : List (Fin 3)).Nodup; decide) (by change 2 < 2^2; decide)
  let x := Tree.two (leaf 0) (leaf 1)
  let p := limit a 2
  let buf : Spine.State := ⟨fun _ => .inl p,u.mem⟩
  let d := Registers.merge Spine.low buf u
  let s := ((d.set 27 (.inl (Spine.address a x))).set 15 (.inl 41))
  have regs (i : Fin 24) (hi : i ≠ 15) : (Spine.view s).regs i = u.regs i := by
    change s.regs (Spine.low i) = _
    have ne : Spine.low i ≠ 15 := fun h => hi (Spine.low.injective (show _ = Spine.low 15 from h))
    have other : Spine.low i ≠ 27 := by
      intro eq
      have : i.val = 27 := congrArg Fin.val eq
      omega
    simp [s,d,Data.set,ne,other]
  have high (i : Fin 40) (hi : i = 24 ∨ i = 25) : s.regs i = .inl p := by
    have old : d.regs i = buf.regs i := by
      apply Registers.other
      intro j hj
      have : j.val = i.val := congrArg Fin.val hj
      omega
    simp [s,Data.set,show i ≠ 27 by omega,show i ≠ 15 by omega,old,buf]
  have third := out.edits.keep (ready 2) (by decide)
    (by change ([2] : List (Fin 3)).Disjoint [0,1]; simp)
  have args : Spine.Enter 14 2 a f s p x (leaf 2) :=
    ⟨out.bank.frame rfl (fun i hi => regs i (by omega)),out.present.frame rfl,
      third.frame rfl,rfl,rfl,high 25 (by decide),high 24 (by decide)⟩
  obtain ⟨t,q,run,res⟩ := Spine.join_spec args
    (by change ([0,1,2] : List (Fin 3)).Nodup; decide)
    (by change 3 < 2^2; decide) le_rfl (Spine.stack_fit _ (by decide) (by decide))
  let r := (join ⟨1,x⟩ ⟨0,leaf 2⟩).1
  have key : r.tree.key = 0 := by
    change (Tree.three ((leaf 0).shift 0) ((leaf 1).shift 0) (leaf 2)).key = 0
    simp [leaf,Tree.key,Tree.best,Tree.three,Tree.leaf,Tree.shift,Raw.shift,Raw.best,lower]
  have ptr : t.regs 15 = .inl (a.addr 1 r.tree.key) := res.ptr
  have link : q 0 2 = some (r.tree.key,2) := res.tree.inner.2.2.2.2.2
  have lp := res.ready.init.table.ptr 0 (by decide) 2
  have off := res.ready.init.table.off 0 (by decide) 2
  rw [link] at lp off
  rw [key] at ptr lp off
  let z := Rope.pack r.tree
  have keys : z.keys = [0,1,2] := rfl
  have start := Spine.startCall res.ready 34 (by decide) (by decide) 2
  obtain ⟨v,k,cut,done,_⟩ := PathCut.splitPath_spec (r := z) (i := 2) start
    (Present.frame res.tree rfl) res.ptr rfl (by rw [keys]; decide)
    (by rw [Spine.Sized,keys]; decide) (by change 2 ≤ 3; decide)
    res.sp le_rfl (Spine.stack_room _ (by decide) (by decide))
  have free : k 0 2 = none := done.snd.2
  have cleared := done.ready.init.table.ptr 0 (by decide) 2
  have offset := done.ready.init.table.off 0 (by decide) 2
  rw [free] at cleared offset
  exact ⟨u,e,s,t,rfl,run,ptr,lp,off,v,cut,done.rp,cleared,offset⟩

end RAMLib.Algebraic.PathNode.Tests
