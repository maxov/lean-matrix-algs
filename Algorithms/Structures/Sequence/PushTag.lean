module
public import Algorithms.Structures.Sequence.Branches

/-! Propagate a tag to siblings. Each child update preserves the
other subtrees, the pointer table, the log and the caller's stack. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathNode
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup
variable {α : Type} {h b w p : ℕ} {a : Layout α} {s t : Machine}
    {x y z : Tree α h}

variable {d : ℝ} {u : Machine} {ks ls : List α}

/-- Registers remaining live while propagating a tag. -/
abbrev live (i : Fin 24) := i ≠ 13 ∧ i ≠ 15 ∧ i ≠ 21 ∧ i ≠ 23

structure Pushed (a : Layout α) (s t : Machine) (ks : List α) : Prop where
  regs : ∀ i, live i → t.regs i = s.regs i
  rest : ∀ j ≥ a.start, t.mem j = s.mem j
  outside : ∀ n k, k ∉ ks → Same a s t n k

theorem Pushed.thenPush (p : Pushed a s t ks) (q : Pushed a t u ls) :
    Pushed a s u (ks++ls) := by
  refine ⟨fun i hi => (q.regs i hi).trans (p.regs i hi),
    fun j hj => (q.rest j hj).trans (p.rest j hj),?_⟩
  intro n k hk j lo hi
  rw [List.mem_append,not_or] at hk
  exact (q.outside n k hk.2 j lo hi).trans (p.outside n k hk.1 j lo hi)

theorem Pushed.keep (p : Pushed a s t ks) (ok : Lives a s x)
    (dis : x.keys.Disjoint ks) : Lives a t x :=
  ok.frame (fun n _ k hk => p.outside n k (dis hk))

structure Tags (a : Layout α) (s : Machine) (d : ℝ) : Prop where
  base : s.regs 20 = .inl a.start
  one : s.regs 1 = .inl 1
  delta : s.regs 14 = .inr d
  zero : s.regs 0 = .inl 0

theorem Pushed.tags (p : Pushed a s t ks) (h : Tags a s d) : Tags a t d :=
  ⟨(p.regs 20 (by decide)).trans h.base,(p.regs 1 (by decide)).trans h.one,
   (p.regs 14 (by decide)).trans h.delta,(p.regs 0 (by decide)).trans h.zero⟩

def push (i : Fin 24) : Code real 24 := .seq (.op (.copy 15 i)) shift

theorem push_spec (ar : Arena w b a) (ht : h < b) (tags : Tags a s d)
    (ok : Lives a s x) {i : Fin 24} (ptr : s.regs i = .inl (a.addr h x.key)) :
    ∃ t, Exec w (push i) s t 11 ∧ Lives a t (x.shift d) ∧ Pushed a s t x.keys := by
  let v := s.set 15 (.inl (a.addr h x.key))
  have step := exec_copy (dst := 15) ptr
    (Nat.lt_of_succ_lt (a.range (room_of_space ar.toSpace) h ht x.key).2)
  have old : Lives a v x := ok.frame (fun _ _ _ _ _ _ _ => rfl)
  obtain ⟨t,run,valid,f,frame⟩ := shift_spec ar ht old rfl tags.base tags.one tags.delta
  refine ⟨t,step.seq run,valid,⟨?_,?_,?_⟩⟩
  · intro j hj
    rw [f j hj.1 hj.2.2.1 hj.2.2.2]
    simp [v,Data.set,hj.2.1]
  · intro j hj
    have := ar.bound _ ht x.key
    exact frame j (.inr (by omega))
  · intro n k hk j lo hi
    have ne : k ≠ x.key := by rintro rfl; exact hk x.key_mem
    have := slots (a := a) (n := n) (m := h) (.inr ne)
    exact frame j (by omega)

def pushTwo : Code real 24 := .seq (push 3) (push 4)

theorem pushTwo_spec (ar : Arena w b a) (ht : h < b) (tags : Tags a s d)
    (l : Lives a s x) (r : Lives a s y) (dis : x.keys.Disjoint y.keys)
    (lp : s.regs 3 = .inl (a.addr h x.key)) (rp : s.regs 4 = .inl (a.addr h y.key)) :
    ∃ t, Exec w pushTwo s t 22 ∧ Lives a t (x.shift d) ∧ Lives a t (y.shift d) ∧
      Pushed a s t (x.keys++y.keys) := by
  obtain ⟨u,e,hl,p⟩ := push_spec ar ht tags l lp
  obtain ⟨v,f,hr,q⟩ := push_spec ar ht (p.tags tags) (p.keep r dis.symm)
    ((p.regs 4 (by decide)).trans rp)
  exact ⟨v,e.seq f,q.keep hl (by rwa [Tree.keys_shift]),hr,p.thenPush q⟩


def propagate : Code real 24 :=
  .seq pushTwo (.branch (belowLength 0 5) (push 5) .skip)

theorem propagate_two (ar : Arena w b a) (ht : h < b) (tags : Tags a s d)
    (l : Lives a s x) (r : Lives a s y) (dis : x.keys.Disjoint y.keys)
    (lp : s.regs 3 = .inl (a.addr h x.key)) (rp : s.regs 4 = .inl (a.addr h y.key))
    (empty : s.regs 5 = .inl 0) :
    ∃ t, Exec w propagate s t 24 ∧ Lives a t (x.shift d) ∧ Lives a t (y.shift d) ∧
      Pushed a s t (x.keys++y.keys) := by
  obtain ⟨u,e,hl,hr,p⟩ := pushTwo_spec ar ht tags l r dis lp rp
  have pos : 0 < 2^w := Nat.two_pow_pos _
  have test := wordLt_eval pos pos (p.tags tags).zero ((p.regs 5 (by decide)).trans empty)
  exact ⟨u,e.seq (.branch_neg (n := 0) (test.trans (by simp)) .skip),hl,hr,p⟩

theorem propagate_three (ar : Arena w b a) (ht : h < b) (tags : Tags a s d)
    (l : Lives a s x) (m : Lives a s y) (r : Lives a s z)
    (nd : (x.keys++(y.keys++z.keys)).Nodup)
    (lp : s.regs 3 = .inl (a.addr h x.key)) (mp : s.regs 4 = .inl (a.addr h y.key))
    (rp : s.regs 5 = .inl (a.addr h z.key)) :
    ∃ t, Exec w propagate s t 34 ∧ Lives a t (x.shift d) ∧ Lives a t (y.shift d) ∧
      Lives a t (z.shift d) ∧ Pushed a s t (x.keys++(y.keys++z.keys)) := by
  rw [← List.append_assoc,List.nodup_append,List.nodup_append] at nd
  have dis : (x.keys++y.keys).Disjoint z.keys := fun _ h k => nd.2.2 _ h _ k rfl
  obtain ⟨u,e,hl,hm,p⟩ := pushTwo_spec ar ht tags l m (fun _ h k => nd.1.2.2 _ h _ k rfl) lp mp
  have addr := (p.regs 5 (by decide)).trans rp
  obtain ⟨pos,size⟩ := a.range (room_of_space ar.toSpace) h ht z.key
  have test := wordLt_eval (by omega : 0 < 2^w) (Nat.lt_of_succ_lt size) (p.tags tags).zero addr
  obtain ⟨v,f,hr,q⟩ := push_spec ar ht (p.tags tags) (p.keep r dis.symm) addr
  refine ⟨v,e.seq (.branch_pos (n := 11) (test.trans (by simp [pos])) f),q.keep hl ?_,
    q.keep hm ?_,hr,by rw [← List.append_assoc]; exact p.thenPush q⟩
  · rw [Tree.keys_shift]; exact fun _ hx => dis (List.mem_append_left _ hx)
  · rw [Tree.keys_shift]; exact fun _ hy => dis (List.mem_append_right _ hy)

end RAMLib.Algebraic.PathNode
