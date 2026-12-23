module
public import Algorithms.Structures.Sequence.PushTag

/-! Read a branch and propagate its pending adjustment to the
children. The two or three output pointers name the exact trees produced
by the pure sequence operation, including the deferred shifts. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathNode
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup
variable {α : Type} {h b w p : ℕ} {a : Layout α} {s t : Machine}
    {x y z : Tree α h}

def inspectRoot : Code real 24 :=
  .seq (locateSlot 15) (Record.read 21 1 [16,14,17,3,4,5])

def openBranch : Code real 24 := .seq inspectRoot propagate

structure Seen (a : Layout α) (s t : Machine) (x : Tree α h) (d : ℝ) : Prop where
  tags : Tags a t d
  value : tag d x.val
  ptrs : [t.regs 3,t.regs 4,t.regs 5] = links a x.val
  regs : ∀ i, i.val ≤ 2 ∨ i = 12 ∨ i = 15 ∨ i = 20 ∨ i = 22 → t.regs i = s.regs i
  mem : t.mem = s.mem

theorem inspect_spec (ar : Arena w b a) (len : x.items.length < 2^b) (node : Node a s x.val)
    (ptr : s.regs 15 = .inl (a.addr h x.key)) (setup : Setup a p s)
    (base : s.regs 20 = .inl a.start) :
    ∃ t d, Exec w inspectRoot s t 15 ∧ Seen a s t x d := by
  have level := Rope.height_lt x len
  obtain ⟨u,run,atP,same,mem⟩ := locateSlot_spec ar level ptr base
  have space := (ar.bound _ level x.key).trans ar.start
  obtain ⟨d,ht,packed⟩ := node
  obtain ⟨t,e,_,regs,keep,eq⟩ := Record.read_spec [16,14,17,3,4,5] atP
    ((same 1 (by decide) (by decide)).trans setup.one) (by decide) (by decide)
    (by decide) (by decide) space (size_cells a x.val d)
    (packed.frame (fun j _ _ => congrFun mem j)) (valid_cells ar len d)
  simp only [cells,List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.cons.injEq] at regs
  have fixed (i : Fin 24) (hi : i.val ≤ 2 ∨ i = 12 ∨ i = 15 ∨ i = 20 ∨ i = 22) : t.regs i = s.regs i :=
    (keep i (by omega) (by simp; omega)).trans (same i (by omega) (by omega))
  exact ⟨t,d,run.seq e,⟨⟨(fixed 20 (by decide)).trans base,
    (fixed 1 (by decide)).trans setup.one,regs.2.1,(fixed 0 (by decide)).trans setup.zero⟩,
    ht,regs.2.2.2,fixed,eq.trans mem⟩⟩

def Children (a : Layout α) (t : Machine) : Branch α h → Prop
  | .two x y => Lives a t x ∧ Lives a t y ∧ t.regs 3 = .inl (a.addr h x.key) ∧
      t.regs 4 = .inl (a.addr h y.key) ∧ t.regs 5 = .inl 0
  | .three x y z => Lives a t x ∧ Lives a t y ∧ Lives a t z ∧
      t.regs 3 = .inl (a.addr h x.key) ∧ t.regs 4 = .inl (a.addr h y.key) ∧
      t.regs 5 = .inl (a.addr h z.key)

def cost : Branch α h → ℕ
  | .two .. => 39
  | .three .. => 49

structure Opened (a : Layout α) (s t : Machine) (x : Tree α (h+1)) : Prop where
  children : Children a t x.children
  regs : ∀ i, i.val ≤ 2 ∨ i = 12 ∨ i = 20 ∨ i = 22 → t.regs i = s.regs i
  rest : ∀ j ≥ a.start, t.mem j = s.mem j
  outside : ∀ n k, k ∉ x.keys → Same a s t n k

theorem open_spec {x : Tree α (h+1)} (ar : Arena w b a) (len : x.items.length < 2^b)
    (ok : Lives a s x) (nd : x.keys.Nodup)
    (ptr : s.regs 15 = .inl (a.addr (h+1) x.key)) (setup : Setup a p s)
    (base : s.regs 20 = .inl a.start) :
    ∃ t, Exec w openBranch s t (cost x.children) ∧ Opened a s t x := by
  have ht : h < b := Nat.lt_of_succ_lt (Rope.height_lt x len)
  obtain ⟨u,d,read,seen⟩ := inspect_spec ar len ok.1 ptr setup base
  have finish {v : Machine} (out : Pushed a u v x.keys) (kids : Children a v x.children) :
      Opened a s v x := by
    refine ⟨kids,fun i hi => (out.regs i (by unfold live; omega)).trans (seen.regs i (by omega)),
      fun j hj => (out.rest j hj).trans (congrFun seen.mem j),?_⟩
    exact fun n k hk j lo hi => (out.outside n k hk j lo hi).trans (congrFun seen.mem j)
  have valid : Lives a u x := ok.frame (fun _ _ _ _ j _ _ => congrFun seen.mem j)
  have tagEq := seen.value
  have ptrs := seen.ptrs
  obtain ⟨r,g⟩ := x
  cases r with
  | two n w c l r =>
    let x : Tree α h := ⟨l,g.1⟩
    let y : Tree α h := ⟨r,g.2.1⟩
    change d = c at tagEq
    subst d
    simp only [links,List.cons.injEq] at ptrs
    have keys : Tree.keys (⟨Raw.two n w c l r,g⟩ : Tree α (h+1)) = x.keys++y.keys := by
      simp [x,y,Tree.keys,Tree.items,Raw.items,List.map_map,offset,Function.comp_def]
    rw [keys,List.nodup_append] at nd
    obtain ⟨v,run,left,right,out⟩ := propagate_two (x := x) (y := y) ar ht seen.tags
      valid.2.1 valid.2.2 (fun _ a b => nd.2.2 _ a _ b rfl) ptrs.1 ptrs.2.1 ptrs.2.2.1
    refine ⟨v,read.seq run,finish (by rw [keys]; exact out) ?_⟩
    change Children a v (.two (x.shift c) (y.shift c))
    simp only [Children,Tree.key_shift]
    exact ⟨left,right,(out.regs 3 (by decide)).trans ptrs.1,
      (out.regs 4 (by decide)).trans ptrs.2.1,(out.regs 5 (by decide)).trans ptrs.2.2.1⟩
  | three n w c l m r =>
    let x : Tree α h := ⟨l,g.1⟩
    let y : Tree α h := ⟨m,g.2.1⟩
    let z : Tree α h := ⟨r,g.2.2.1⟩
    change d = c at tagEq
    subst d
    simp only [links,List.cons.injEq] at ptrs
    have keys : Tree.keys (⟨Raw.three n w c l m r,g⟩ : Tree α (h+1)) =
        x.keys++(y.keys++z.keys) := by
      simp [x,y,z,Tree.keys,Tree.items,Raw.items,List.map_map,offset,Function.comp_def]
    rw [keys] at nd
    obtain ⟨v,run,left,mid,right,out⟩ := propagate_three (x := x) (y := y) (z := z) ar ht
      seen.tags valid.2.1 valid.2.2.1 valid.2.2.2 nd ptrs.1 ptrs.2.1 ptrs.2.2.1
    refine ⟨v,read.seq run,finish (by rw [keys]; exact out) ?_⟩
    change Children a v (.three (x.shift c) (y.shift c) (z.shift c))
    simp only [Children,Tree.key_shift]
    exact ⟨left,mid,right,(out.regs 3 (by decide)).trans ptrs.1,
      (out.regs 4 (by decide)).trans ptrs.2.1,(out.regs 5 (by decide)).trans ptrs.2.2.1⟩

end RAMLib.Algebraic.PathNode
