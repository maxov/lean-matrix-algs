module
public import Algorithms.Structures.Sequence.BranchLog

/-! Close a path by marking the root and applying the pending edits.
The log's start remains in register 22 and register 12 follows its end. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathNode
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup
variable {α : Type} {h b w p : ℕ} {a : Layout α} {s t : Machine}
    {x y z : Tree α h}

variable {us vs : Log α} {g : Guide α}

theorem chain {u v : State} (left : LogAt a u p us)
    (right : LogAt a v (p+3*us.length) vs)
    (same : ∀ j < p+3*us.length, v.mem j = u.mem j) :
    LogAt a v p (us++vs) := by
  induction us generalizing p with
  | nil => exact right
  | cons i is ih =>
    obtain ⟨e,h⟩ := left
    have eq : p+3*(i::is).length = p+3+3*is.length := by rw [List.length_cons]; omega
    rw [eq] at right same
    exact ⟨⟨(same p (by omega)).trans e.addr,(same _ (by omega)).trans e.link,
      (same _ (by omega)).trans e.off⟩,ih h right same⟩

theorem before (table : Stored w b a.addr g (Registers.view window s))
    (same : ∀ j < a.buffer b, t.mem j = s.mem j) :
    Stored w b a.addr g (Registers.view window t) := by
  have bound (n) (hn : n < b) (k : α) : a.addr n k+1 < a.buffer b := by
    have := Nat.mul_le_mul_right a.size hn
    rw [Nat.succ_mul] at this
    have := (a.label k).isLt
    unfold Layout.buffer Layout.addr
    omega
  exact ⟨table.range,fun n hn k => (same _ (by have := bound n hn k; omega)).trans (table.ptr n hn k),
    fun n hn k => (same _ (bound n hn k)).trans (table.off n hn k)⟩

def markRoot : Code real 24 :=
  .seq (Record.emit 12 1 [15,0,0]) <|
  .seq (.op (.copy 3 22)) (.op (.copy 6 12))

def flush : Code real 24 := .seq markRoot (Registers.rename window applyWrites)

theorem room_of_space (sp : Space w b a) : a.room w b :=
  (Nat.le_add_right _ _).trans sp.room.le

theorem prepare (sp : Space w b a) (atStart : Setup a (a.buffer b) s)
    (base : s.regs 22 = .inl (a.buffer b))
    (table : Stored w b a.addr g (Registers.view window s))
    (done : Built a (a.buffer b) s t x us) (len : x.items.length < 2^b)
    (short : us.length + 1 ≤ capacity b) :
    ∃ u, Exec w markRoot t u 8 ∧
      Prepared w b a g (us ++ (Rope.pack x).mark) (Registers.view window u) ∧
      (∀ i, i ≠ 3 → i ≠ 6 → i ≠ 12 → u.regs i = t.regs i) ∧
      ∀ j, j < a.buffer b ∨ a.buffer b + 3*(us.length+1) ≤ j → u.mem j = s.mem j := by
  have high := sp.room
  obtain ⟨log,pos,f,frame⟩ := done.log
  have addr := fit (room_of_space sp) len
  have hi : a.buffer b + 3*us.length + 3 < 2^w := by omega
  have ok : Record.Valid w (K := ℝ) [.inl (a.addr h x.key),.inl 0,.inl 0] := by
    simp [Record.Valid,admissible]
    exact addr
  obtain ⟨d,run,cursor,cells,regs,keep⟩ := Record.emit_spec [15,0,0] pos
    ((f 1 (by decide)).trans atStart.one) (by decide) (by decide) hi
    (by simp [done.root.ptr,f 0 (by decide),atStart.zero]) ok
  have old := (regs 22 (by decide)).trans ((f 22 (by decide)).trans base)
  let u := (d.set 3 (.inl (a.buffer b))).set 6 (.inl (a.buffer b + 3*us.length + 3))
  have e : Exec w markRoot t u 8 := run.seq ((exec_copy old (by omega : a.buffer b < 2^w)).seq
    (exec_copy (n := a.buffer b + 3*us.length + 3) (by exact cursor) hi))
  have limit : a.buffer b + 3*(us ++ (Rope.pack x).mark).length =
      a.buffer b + 3*us.length + 3 := by
    rw [List.length_append,show (Rope.pack x).mark.length = 1 by rfl]; omega
  have same (j) (hj : j < a.buffer b ∨ a.buffer b + 3*(us.length+1) ≤ j) :
      u.mem j = s.mem j :=
    (keep j (by simp only [List.length_cons,List.length_nil]; omega)).trans (frame j (by omega))
  refine ⟨u,e,⟨sp,before table (fun j h => same j (.inl h)),?_,?_⟩,?_,same⟩
  · rw [limit]
    exact ⟨(regs 0 (by decide)).trans ((f 0 (by decide)).trans atStart.zero),
      (regs 1 (by decide)).trans ((f 1 (by decide)).trans atStart.one),rfl,rfl⟩
  · obtain ⟨i,j,k,_⟩ := cells
    exact chain log ⟨⟨i,j,k⟩,trivial⟩ (fun j h => keep j (.inl h))
  · intro i ne3 ne6 ne12
    simp [u,Data.set,ne3,ne6,regs i ne12]


variable [DecidableEq α]

structure Returned (a : Layout α) (b : ℕ) (t : Machine) (x : Tree α h) : Prop where
  root : Child a t x 15 17 16
  zero : t.regs 0 = .inl 0
  one : t.regs 1 = .inl 1
  step : t.regs 2 = .inl (2*a.size)
  buffer : t.regs 22 = .inl (a.buffer b)

structure Published (w b : ℕ) (a : Layout α) (g : Guide α) (s t : Machine)
    (x : Tree α h) (us : Log α) : Prop where
  table : Stored w b a.addr (g.run (us ++ (Rope.pack x).mark)) (Registers.view window t)
  index : Guide.Root (g.run (us ++ (Rope.pack x).mark)) x
  result : Returned a b t x
  base : t.regs 20 = s.regs 20
  frame : ∀ j, j < a.start ∨ a.buffer b + 3*(us.length+1) ≤ j → t.mem j = s.mem j

theorem flush_spec (sp : Space w b a) (atStart : Setup a (a.buffer b) s)
    (base : s.regs 22 = .inl (a.buffer b))
    (table : Stored w b a.addr g (Registers.view window s))
    (done : Built a (a.buffer b) s t x us) (len : x.items.length < 2^b)
    (short : us.length + 1 ≤ capacity b) (nd : x.keys.Nodup) (plan : Guide.Builds g x us) :
    ∃ v, Exec w flush t v (8 + (12*(us.length+1)+2)) ∧ Published w b a g s v x us := by
  obtain ⟨d,mark,init,keep,fr⟩ := prepare sp atStart base table done len short
  have ready : Rope.Installs g (Rope.pack x) us := plan
  have sz : (us ++ (Rope.pack x).mark).length = us.length+1 := by rw [List.length_append]; rfl
  obtain ⟨u,out,index⟩ := install ready.close nd
    (by rw [Rope.keys,List.length_map]; exact len) (by rwa [sz]) init
  have applyLog := Registers.exec window out.run
  rw [sz] at applyLog
  have outside (i : Fin 24) (hi : i = 2 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 20 ∨ i = 22) :
      (Registers.merge window d u).regs i = t.regs i := by
    rw [Registers.other,keep i (by omega) (by omega) (by omega)]
    intro j eq
    have e := congrArg Fin.val eq
    simp only [window,Function.Embedding.coeFn_mk] at e
    split at e <;> omega
  have live := done.log.2.2.1
  refine ⟨_,mark.seq applyLog,⟨?_,index,?_,(outside 20 (by decide)).trans (live 20 (by decide)),?_⟩⟩
  · rw [Registers.view_merge]; exact out.table
  · exact ⟨⟨(outside 15 (by decide)).trans done.root.ptr,
      (outside 17 (by decide)).trans done.root.size,(outside 16 (by decide)).trans done.root.val⟩,
      (Registers.read window d u 0).trans out.cursor.zero,(Registers.read window d u 1).trans out.cursor.one,
      (outside 2 (by decide)).trans ((live 2 (by decide)).trans atStart.step),
      (outside 22 (by decide)).trans ((live 22 (by decide)).trans base)⟩
  intro j hj
  have order : a.start ≤ a.buffer b := Nat.le_add_right _ _
  exact (out.frame j (by omega)).trans (fr j (by omega))

structure Start (w b : ℕ) (a : Layout α) (g : Guide α) (s : Machine) : Prop where
  space : Space w b a
  setup : Setup a (a.buffer b) s
  base : s.regs 22 = .inl (a.buffer b)
  table : Stored w b a.addr g (Registers.view window s)

theorem publishTwo (init : Start w b a g s) (l : Child a s x 3 6 9) (r : Child a s y 4 7 10)
    (hl : Guide.Inner g x) (hr : Guide.Inner g y) (nd : (Tree.two x y).keys.Nodup)
    (len : (Tree.two x y).items.length < 2^b) :
    ∃ v, Exec w (.seq joinTwo flush) s v 65 ∧
      Published w b a g s v (Tree.two x y) (Guide.pair x y) := by
  have space := init.space.room
  have c : 3 ≤ capacity b := by unfold capacity; omega
  obtain ⟨t,run,built⟩ := joinTwo_spec init.setup l r (room_of_space init.space)
    init.space.wide len (by omega)
  obtain ⟨u,e,out⟩ := flush_spec init.space init.setup init.base init.table built len c nd
    (Guide.build_two hl.keep hr.keep)
  exact ⟨u,run.seq e,out⟩

theorem publishThree (init : Start w b a g s) (l : Child a s x 3 6 9) (m : Child a s y 4 7 10)
    (r : Child a s z 5 8 11) (hl : Guide.Inner g x) (hm : Guide.Inner g y)
    (hr : Guide.Inner g z) (nd : (Tree.three x y z).keys.Nodup)
    (len : (Tree.three x y z).items.length < 2^b) :
    ∃ v, Exec w (.seq joinThree flush) s v 88 ∧
      Published w b a g s v (Tree.three x y z) (Guide.triple x y z) := by
  have space := init.space.room
  have c : 4 ≤ capacity b := by unfold capacity; omega
  obtain ⟨t,run,built⟩ := joinThree_spec init.setup l m r (room_of_space init.space)
    init.space.wide len (by omega)
  obtain ⟨u,e,out⟩ := flush_spec init.space init.setup init.base init.table built len c nd
    (Guide.build_three hl.keep hm.keep hr.keep)
  exact ⟨u,run.seq e,out⟩

end RAMLib.Algebraic.PathNode
