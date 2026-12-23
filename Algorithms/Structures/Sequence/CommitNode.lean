module
public import Algorithms.Structures.Sequence.SaveNode

/-! Store the branch, mark the new root and install all pending
links. The frame leaves every other node record unchanged. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathNode
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup
variable {α : Type} {h b w p : ℕ} {a : Layout α} {s t : Machine}
    {x y z : Tree α h}

variable {g : Guide α} {us : Log α} {v : Machine}

theorem after (table : Stored w b a.addr g (Registers.view window s))
    (same : ∀ j ≥ a.start, t.mem j = s.mem j) :
    Stored w b a.addr g (Registers.view window t) := by
  have lo (n) (k : α) : a.start ≤ a.addr n k := Nat.le_add_right _ _
  exact ⟨table.range,fun n hn k => (same _ (lo n k)).trans (table.ptr n hn k),
    fun n hn k => (same _ (Nat.le_succ_of_le (lo n k))).trans (table.off n hn k)⟩

theorem Built.descendants (ar : Arena w b a) (ht : h < b)
    (done : Built a (a.buffer b) s t x us) (kids : descendants a s x.val) :
    descendants a t x.val := by
  apply descendants_frame kids
  intro n hn k _ j lo hi
  have limit := ar.bound n (hn.trans ht) k
  have : a.start ≤ a.buffer b := Nat.le_add_right _ _
  exact done.log.2.2.2 j (.inl (by omega))

variable [DecidableEq α]

structure Committed (w b : ℕ) (a : Layout α) (g : Guide α) (s t : Machine)
    (x : Tree α h) (us : Log α) : Prop where
  table : Stored w b a.addr (g.run (us ++ (Rope.pack x).mark)) (Registers.view window t)
  index : Guide.Root (g.run (us ++ (Rope.pack x).mark)) x
  lives : Lives a t x
  result : Returned a b t x
  base : t.regs 20 = .inl a.start
  frame : ∀ j, (j < slot a h x.key ∨ slot a h x.key + 6 ≤ j) →
    (j < a.start ∨ a.buffer b + 3*(us.length+1) ≤ j) → t.mem j = s.mem j

def commitNode (i j k : Fin 24) : Code real 24 := .seq (save i j k) flush

theorem commit_spec (init : Start w b a g s) (ar : Arena w b a) (base : s.regs 20 = .inl a.start)
    (built : Built a (a.buffer b) s t x us) (kids : descendants a s x.val)
    (len : x.items.length < 2^b) (nd : x.keys.Nodup) (plan : Guide.Builds g x us)
    (short : us.length + 1 ≤ capacity b) (tagged : tag 0 x.val)
    {i j k : Fin 24} (below : i.val < 12 ∧ j.val < 12 ∧ k.val < 12)
    (ptrs : [s.regs i,s.regs j,s.regs k] = links a x.val) :
    ∃ v, Exec w (commitNode i j k) t v (15+(8+(12*(us.length+1)+2))) ∧
      Committed w b a g s v x us := by
  obtain ⟨log,pos,f,frame⟩ := built.log
  have ht := Rope.height_lt x len
  have addr := ar.bound h ht x.key
  have order : a.start ≤ a.buffer b := Nat.le_add_right _ _
  obtain ⟨u,run,sv⟩ := save_spec ar len ((f 20 (by decide)).trans base)
    ((f 1 (by decide)).trans init.setup.one) built.root built.zero tagged
    (built.descendants ar ht kids) (i := i) (j := j) (k := k) (by omega)
    (by rwa [f i (by omega),f j (by omega),f k (by omega)])
  let d := u.set 12 (.inl (a.buffer b))
  have keep (n : Fin 24) (hn : n.val < 12 ∨ n = 20 ∨ n = 22) : d.regs n = s.regs n := by
    have diff : n ≠ 12 := by omega
    simp only [d,Data.set,Function.update_of_ne diff]
    exact (sv.regs n (by omega) (by omega)).trans (f n (by omega))
  have setup : Setup a (a.buffer b) d :=
    ⟨(keep 0 (by decide)).trans init.setup.zero,(keep 1 (by decide)).trans init.setup.one,
     (keep 2 (by decide)).trans init.setup.step,rfl⟩
  have table : Stored w b a.addr g (Registers.view window d) :=
    after (before (t := t) init.table (fun j hj => frame j (.inl hj)))
      (fun j hj => sv.frame j (.inr (by omega)))
  have ok : Built a (a.buffer b) d u x us := by
    refine ⟨⟨(sv.regs 15 (by decide) (by decide)).trans built.root.ptr,
      (sv.regs 17 (by decide) (by decide)).trans built.root.size,
      (sv.regs 16 (by decide) (by decide)).trans built.root.val⟩,
      (sv.regs 19 (by decide) (by decide)).trans built.zero,⟨log.keep ?_,
      (sv.regs 12 (by decide) (by decide)).trans pos,?_,fun _ _ => rfl⟩⟩
    · exact fun j hj => sv.frame j (.inr (by omega))
    · intro n hn
      simp [d,Data.set,show n ≠ 12 by omega]
  obtain ⟨v,exec,out⟩ := flush_spec ar.toSpace setup ((keep 22 (by decide)).trans init.base)
    table ok len short nd plan
  refine ⟨v,run.seq exec,⟨out.table,out.index,sv.lives.frame ?_,out.result,
    out.base.trans ((keep 20 (by decide)).trans base),?_⟩⟩
  · intro n hn k _ j lo hi
    have := ar.bound n (hn.trans_lt ht) k
    exact out.frame j (.inl (by omega))
  · intro j hj hj'
    exact (out.frame j hj').trans ((sv.frame j hj).trans (frame j (by omega)))


def buildTwo : Code real 24 := .seq joinTwo (commitNode 3 4 0)
def buildThree : Code real 24 := .seq joinThree (commitNode 3 4 5)

structure Present (a : Layout α) (g : Guide α) (s : Machine) (x : Tree α h) : Prop where
  lives : Lives a s x
  inner : Guide.Inner g x

theorem buildTwo_spec (init : Start w b a g s) (ar : Arena w b a) (base : s.regs 20 = .inl a.start)
    (l : Child a s x 3 6 9) (r : Child a s y 4 7 10) (hl : Present a g s x) (hr : Present a g s y)
    (nd : (Tree.two x y).keys.Nodup) (len : (Tree.two x y).items.length < 2^b) :
    ∃ v, Exec w buildTwo s v 80 ∧ Committed w b a g s v (Tree.two x y) (Guide.pair x y) := by
  have space := ar.room
  have c : 3 ≤ capacity b := by unfold capacity; omega
  obtain ⟨t,run,built⟩ := joinTwo_spec init.setup l r (room_of_space ar.toSpace) ar.wide len (by omega)
  obtain ⟨u,e,out⟩ := commit_spec init ar base built ⟨hl.lives,hr.lives⟩ len nd
    (Guide.build_two hl.inner.keep hr.inner.keep) c rfl (i := 3) (j := 4) (k := 0)
    (by decide) (by rw [l.ptr,r.ptr,init.setup.zero]; rfl)
  exact ⟨u,run.seq e,out⟩

theorem buildThree_spec (init : Start w b a g s) (ar : Arena w b a) (base : s.regs 20 = .inl a.start)
    (l : Child a s x 3 6 9) (m : Child a s y 4 7 10) (r : Child a s z 5 8 11)
    (hl : Present a g s x) (hm : Present a g s y) (hr : Present a g s z)
    (nd : (Tree.three x y z).keys.Nodup) (len : (Tree.three x y z).items.length < 2^b) :
    ∃ v, Exec w buildThree s v 103 ∧
      Committed w b a g s v (Tree.three x y z) (Guide.triple x y z) := by
  have space := ar.room
  have c : 4 ≤ capacity b := by unfold capacity; omega
  obtain ⟨t,run,built⟩ := joinThree_spec init.setup l m r (room_of_space ar.toSpace)
    ar.wide len (by omega)
  obtain ⟨u,e,out⟩ := commit_spec init ar base built ⟨hl.lives,hm.lives,hr.lives⟩ len nd
    (Guide.build_three hl.inner.keep hm.inner.keep hr.inner.keep) c rfl
    (i := 3) (j := 4) (k := 5) (by decide) (by rw [l.ptr,m.ptr,r.ptr]; rfl)
  exact ⟨u,run.seq e,out⟩

end RAMLib.Algebraic.PathNode
