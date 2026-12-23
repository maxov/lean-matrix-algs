module
public import Algorithms.Structures.Sequence.CutInspect

/-! Save the pointers flanking the selected child on a two-cell stack frame. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathCut
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode Spine
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : Spine.State} {x y z : Tree α h} {xs ys : List α}
variable {i j : ℕ} {r l : Rope α} {part : Partition α h}

def descendOne : Code real 40 :=
  .seq cutStep (.seq (Record.emit 24 1 [37,38]) (.op (.alu .wordSub 26 ![26,1])))

def Saved (a : Layout α) (s : Spine.State) (p : ℕ) (l r : Rope α) :=
  s.mem p = .inl (rootAddr a l) ∧ s.mem (p+1) = .inl (rootAddr a r)

structure Pushed (w b : ℕ) (a : Layout α) (g f : Guide α) (s t : Spine.State) (p : ℕ)
    (z : Partition α h) : Prop where
  ready : Ready w b a f t
  child : Holds a f t z.child
  left : Held a f t z.left
  right : Held a f t z.right
  focus : t.regs 15 = .inl (address a z.child)
  pos : t.regs 34 = .inl z.index
  sp : t.regs 24 = .inl (p+2)
  depth : t.regs 26 = .inl h
  frame : Saved a t p z.left z.right
  edits : Effect a b z.keys g f s t p (p+2)
  regs : ∀ n : Fin 40, n = 33 ∨ n = 39 → t.regs n = s.regs n

theorem descendOne_spec [DecidableEq α] {x : Tree α (h+1)} (ok : Ready w b a g s)
    (tree : Holds a g s x) (ptr : s.regs 15 = .inl (address a x)) (pos : s.regs 34 = .inl i)
    (nd : x.keys.Nodup) (len : x.items.length < 2^b) (atI : i ≤ x.items.length)
    (sp : s.regs 24 = .inl p) (depth : s.regs 26 = .inl (h+1))
    (low : limit a b ≤ p) (room : p+2 < 2^w) :
    ∃ t f, ExecWithin w descendOne s t 185 ∧ Pushed w b a g f s t p (x.children.partition i) := by
  obtain ⟨u,f,run,out⟩ := cutStep_spec ok tree ptr pos nd len atI
  let z := x.children.partition i
  have ht := Rope.height_lt x len
  have fit : h+1 < 2^w := by have := ok.arena.wide; have := Nat.lt_two_pow_self (n := w); omega
  have sz : z.keys.length < 2^b := by rw [Tree.partition_keys,Tree.keys,List.length_map]; exact len
  rw [Partition.keys,List.length_append,List.length_append] at sz
  have sl : Sized b z.left := by unfold Sized; omega
  have sr : Sized b z.right := by unfold Sized; omega
  have good : Record.Valid w (K := ℝ) [.inl (rootAddr a z.left),.inl (rootAddr a z.right)] := by
    simp [Record.Valid,admissible,sl.addr ok.arena,sr.addr ok.arena]
  have one : u.regs 1 = .inl 1 := out.ready.init.setup.one
  have stack := (out.regs 24 (by decide)).trans sp
  obtain ⟨v,e,last,cell,regs,mem⟩ := Record.emit_spec [37,38] stack one (by decide)
    (by simp) room (by simp [out.before,out.after,z]) good
  let t := v.set 26 (.inl h)
  have keep (n : Fin 40) (h1 : n ≠ 24) (h2 : n ≠ 26) : t.regs n = u.regs n := by
    simp [t,Data.set,h2,regs n h1]
  have same (n) (hn : n < p) : t.mem n = u.mem n := mem n (.inl hn)
  obtain ⟨ready,wr⟩ := below_limit (xs := []) out.ready
    (fun n hn => keep n (by omega) (by omega)) (fun n hn => same n (by omega))
  have eff : Effect a b [] f f u t p (p+2) :=
    ⟨⟨wr.guide,wr.cells,fun j _ hj => same j hj⟩,fun j _ hj => mem j (.inr hj)⟩
  have sub := exec_wordSub (dst := 26) (i := h+1) (j := 1)
    ((regs 26 (by decide)).trans ((out.regs 26 (by decide)).trans depth))
    ((regs 1 (by decide)).trans one) fit (by omega)
  refine ⟨t,f,run.seq (e.seq sub).within,
    ⟨ready,eff.toWrote.keep out.child (by omega) (by simp),eff.held out.left sl (by simp),
      eff.held out.right sr (by simp),(keep 15 (by decide) (by decide)).trans out.focus,
      (keep 34 (by decide) (by decide)).trans out.pos,last,rfl,⟨cell.1,cell.2.1⟩,
      (Effect.ofEdits out.edits).trans (eff.mono (by simp) le_rfl le_rfl),?_⟩⟩
  rintro n (rfl|rfl) <;> exact (keep _ (by decide) (by decide)).trans (out.regs _ (by decide))

end RAMLib.Algebraic.PathCut
