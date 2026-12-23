module
public import Algorithms.Structures.Sequence.SpineHeight

/-! Join any two nonempty stored trees by root pointer alone. The
initial stack is empty, and is empty again when the new root is returned. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.Spine
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : State} {x y z : Tree α h} {xs ys : List α}

variable {k d : ℕ} {l : Tree α h} {r : Tree α k}

def goLeft : Code real 40 :=
  .seq (.op (.alu .wordSub 26 ![29,28])) (travel .left)

def goRight : Code real 40 :=
  .seq (.op (.alu .wordSub 26 ![28,29])) <|
  .seq (.op (.copy 30 27)) <| .seq (.op (.copy 27 15)) <|
  .seq (.op (.copy 15 30)) (travel .right)

def joinTrees : Code real 40 :=
  .seq heights (.branch (belowLength 29 28) goRight goLeft)

theorem Joined.before {z : Chunk α} (out : Joined w b a g f t u p z)
    (mem : t.mem = s.mem) (bottom : t.regs 25 = s.regs 25)
    (fixed : ∀ i : Fin 40, 33 ≤ i.val → t.regs i = s.regs i) :
    Joined w b a g f s u p z :=
  ⟨out.ready,out.tree,out.root,out.ptr,(Wrote.same mem).trans out.edits,
    fun j hj hi => (out.upper j hj hi).trans (congrFun mem j),out.sp,
    out.base.trans bottom,fun i hi => (out.fixed i hi).trans (fixed i hi)⟩

theorem left_eq (x : Tree α h) (y : Tree α (h+d)) :
    (join ⟨h,x⟩ ⟨h+d,y⟩).1 = (descend .left x d y).finish := by
  have transport (n) (eq : n = d) (e : h+d = h+n) :
      (prepend x n (y.resize e)).1.finish = (prepend x d y).1.finish := by subst n; rfl
  simp [join,descend_left]
  exact transport _ (Nat.add_sub_cancel_left _ _) _

theorem right_eq (x : Tree α (k+d)) (y : Tree α k) (hd : 0 < d) :
    (join ⟨k+d,x⟩ ⟨k,y⟩).1 = (descend .right y d x).finish := by
  have transport (n) (eq : n = d) (e : k+d = k+n) :
      (append y n (x.resize e)).1.finish = (append y d x).1.finish := by subst n; rfl
  simp [join,show ¬ k+d ≤ k by omega,descend_right]
  exact transport _ (Nat.add_sub_cancel_left _ _) _

variable [DecidableEq α]

theorem goLeft_spec {r : Tree α (h+d)} (ok : Enter w b a g s p l r)
    (le : s.regs 28 = .inl h) (ri : s.regs 29 = .inl (h+d))
    (nd : (l.keys++r.keys).Nodup) (len : (l.keys++r.keys).length < 2^b)
    (fit : h+d < 2^w) (low : limit a b ≤ p) (room : p+2*d < 2^w) :
    ∃ t f, ExecWithin w goLeft s t (275*d+109) ∧
      Joined w b a g f s t p (join ⟨h,l⟩ ⟨h+d,r⟩).1 := by
  have sub := exec_wordSub (dst := 26) ri le fit (Nat.le_add_right _ _)
  rw [Nat.add_sub_cancel_left] at sub
  let u := s.set 26 (.inl d)
  have ready : Ready w b a g u := startCall ok.ready 26 (by decide) (by decide) _
  have eq : groupKeys (descend .left l d r) = l.keys++r.keys := by
    rw [descend_left,groupKeys,(prepend_spec ..).1,List.map_append]; rfl
  obtain ⟨v,f,e,out⟩ := travel_spec (small := l) (large := r) (d := d)
    .left ready (ok.one.frame rfl) (ok.two.frame rfl)
    (by rwa [eq]) (by rwa [eq]) ok.left ok.right ok.stack ok.bottom rfl low room
  rw [left_eq]
  exact ⟨v,f,(sub.within.seq e).mono (by omega),out.before rfl rfl
    (fun i hi => by simp [u,Data.set,show i ≠ 26 by omega])⟩

theorem goRight_spec {l : Tree α (k+d)} (ok : Enter w b a g s p l r) (hd : 0 < d)
    (le : s.regs 28 = .inl (k+d)) (ri : s.regs 29 = .inl k)
    (nd : (l.keys++r.keys).Nodup) (len : (l.keys++r.keys).length < 2^b)
    (fit : k+d < b) (low : limit a b ≤ p) (room : p+2*d < 2^w) :
    ∃ t f, ExecWithin w goRight s t (275*d+112) ∧
      Joined w b a g f s t p (join ⟨k+d,l⟩ ⟨k,r⟩).1 := by
  have fw : k+d < 2^w := fit.trans_le (ok.ready.arena.wide.trans Nat.lt_two_pow_self.le)
  have sub := exec_wordSub (dst := 26) le ri fw (Nat.le_add_right _ _)
  rw [Nat.add_sub_cancel_left] at sub
  let u := (((s.set 26 (.inl d)).set 30 (.inl (address a l))).set 27
    (.inl (address a r))).set 15 (.inl (address a l))
  have ready : Ready w b a g u := startCall (startCall (startCall
    (startCall ok.ready 26 (by decide) (by decide) _) 30 (by decide) (by decide) _)
    27 (by decide) (by decide) _) 15 (by decide) (by decide) _
  have eq : groupKeys (descend .right r d l) = l.keys++r.keys := by
    rw [descend_right,groupKeys,(append_spec ..).1,List.map_append]; rfl
  obtain ⟨v,f,⟨n,bound,e⟩,out⟩ := travel_spec (small := r) (large := l) (d := d)
    .right ready (ok.two.frame rfl) (ok.one.frame rfl)
    (by rwa [eq]) (by rwa [eq]) rfl rfl ok.stack ok.bottom rfl low room
  have lf := (address_fit ok.ready.arena fit l).2
  have rf := (address_fit ok.ready.arena (by omega) r).2
  rw [right_eq _ _ hd]
  refine ⟨v,f,⟨1+(1+(1+(1+n))),by omega,sub.seq ?_⟩,out.before rfl rfl ?_⟩
  · exact thenDo (1+(1+n)) (exec_copy (n := address a l) (by exact ok.left) lf) <|
      thenDo (1+n) (exec_copy (n := address a r) (by exact ok.right) rf) <|
      (exec_copy (n := address a l) rfl lf).seq e
  · intro i hi
    simp [u,Data.set,show i ≠ 15 by omega,show i ≠ 27 by omega,
      show i ≠ 30 by omega,show i ≠ 26 by omega]


theorem join_spec (ok : Enter w b a g s p l r)
    (nd : (l.keys++r.keys).Nodup) (len : (l.items++r.items).length < 2^b)
    (low : limit a b ≤ p) (room : p+2*b < 2^w) :
    ∃ t f, ExecWithin w joinTrees s t (275*b) ∧
      Joined w b a g f s t p (join ⟨h,l⟩ ⟨k,r⟩).1 := by
  have size : (l.keys++r.keys).length < 2^b := by
    simpa only [List.length_append,Tree.keys,List.length_map] using len
  rw [List.length_append] at len
  have hl := Rope.height_lt l (w := b) (by omega)
  have hr := Rope.height_lt r (w := b) (by omega)
  obtain ⟨u,read,ready,left,right,mem,fixed⟩ := heights_spec ok hl hr
  have test := wordLt_eval (by omega : k < 2^w) (by omega : h < 2^w) right left
  by_cases e : h ≤ k
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le e
    obtain ⟨t,f,⟨n,cost,run⟩,out⟩ := goLeft_spec ready left right nd size (by omega) low (by omega)
    exact ⟨t,f,⟨4+(n+2),by omega,read.seq (.branch_neg (test.trans (by simp)) run)⟩,
      out.before mem (ready.bottom.trans ok.bottom.symm) fixed⟩
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le e)
    obtain ⟨t,f,⟨n,cost,run⟩,out⟩ := goRight_spec ready (by omega) left right nd size hl low (by omega)
    exact ⟨t,f,⟨4+(n+1),by omega,read.seq (.branch_pos (test.trans (by simp [show 0 < d by omega])) run)⟩,
      out.before mem (ready.bottom.trans ok.bottom.symm) fixed⟩


omit [DecidableEq α] in
theorem arena_room {n : ℕ} (labels : α ↪ Fin n) (small : n ≤ 2^b) (wide : 2*b+10 ≤ w) :
    limit (arena b labels) b + 4*b + (arena b labels).start + 2*n < 2^w := by
  have h := Nat.lt_two_pow_self (n := b)
  have sq := Nat.mul_le_mul h.le small
  have self := Nat.mul_le_mul h.le h.le
  have step := Nat.mul_le_mul_left (2^b) (by omega : 1 ≤ 2^b)
  rw [Nat.mul_one] at step
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) wide)
  rw [pow_add,two_mul b,pow_add]
  simp only [limit,Layout.buffer,arena,capacity,splitCost,Split.levelCost]
  rw [Nat.mul_add b,Nat.mul_left_comm b 2,Nat.mul_add b]
  omega

omit [DecidableEq α] in
theorem stack_room {n : ℕ} (labels : α ↪ Fin n) (small : n ≤ 2^b) (wide : 2*b+10 ≤ w) :
    limit (arena b labels) b + 4*b < 2^w := by
  have := arena_room labels small wide
  omega

omit [DecidableEq α] in
theorem stack_fit {n : ℕ} (labels : α ↪ Fin n) (small : n ≤ 2^b) (wide : 2*b+10 ≤ w) :
    limit (arena b labels) b + 2*b < 2^w := by
  have := stack_room labels small wide
  omega

end RAMLib.Algebraic.Spine
