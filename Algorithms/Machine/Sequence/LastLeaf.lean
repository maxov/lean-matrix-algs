module
public import Algorithms.Machine.Sequence.PathBank
public import Algorithms.Foundations.Sequence.Boundary

/-! Find the top vertex of a path. The rightmost pointer is
independent of lazy tags, so no record writes are needed. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathNode
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup
variable {α : Type} {h b w p : ℕ} {a : Layout α} {s t : Machine}
    {x y z : Tree α h}

variable {g : Guide α}

def chooseLast : Code real 24 :=
  .branch (belowLength 0 5) (.op (.copy 15 5)) (.op (.copy 15 4))

def stepLast : Code real 24 :=
  .seq inspectRoot (.seq (.op (.copy 16 15)) chooseLast)

def lastLeaf : Code real 24 := .loop (belowLength 0 15) stepLast

def nextLast (a : Layout α) : {n : ℕ} → Raw α n → ℕ
  | 0,_ => 0
  | n+1,.two _ _ _ _ r => a.addr n r.best.1
  | n+1,.three _ _ _ _ _ r => a.addr n r.best.1

theorem chooseLast_spec (ok : Bank w b a g s) (ht : h < b)
    (ptrs : [s.regs 3,s.regs 4,s.regs 5] = links a x.val) :
    ∃ n ≤ 3, Exec w chooseLast s (s.set 15 (.inl (nextLast a x.val))) n := by
  have pos := Nat.two_pow_pos w
  obtain ⟨r,good⟩ := x
  cases r with
  | leaf =>
    simp only [links,List.cons.injEq] at ptrs
    have test := wordLt_eval pos pos ok.init.setup.zero ptrs.2.2.1
    exact ⟨3,le_rfl,.branch_neg (n := 1) (test.trans (by simp)) (exec_copy ptrs.2.1 pos)⟩
  | @two n _ _ _ _ r =>
    simp only [links,List.cons.injEq] at ptrs
    have test := wordLt_eval pos pos ok.init.setup.zero ptrs.2.2.1
    have fit := (a.range (room_of_space ok.init.space) n (by omega) r.best.1).2
    exact ⟨3,le_rfl,.branch_neg (n := 1) (test.trans (by simp))
      (exec_copy ptrs.2.1 (Nat.lt_of_succ_lt fit))⟩
  | @three n _ _ _ _ _ r =>
    simp only [links,List.cons.injEq] at ptrs
    obtain ⟨positive,fit⟩ := a.range (room_of_space ok.init.space) n (by omega) r.best.1
    have test := wordLt_eval pos (Nat.lt_of_succ_lt fit) ok.init.setup.zero ptrs.2.2.1
    exact ⟨2,by decide,.branch_pos (n := 1) (test.trans (by simp [positive]))
      (exec_copy ptrs.2.2.1 (Nat.lt_of_succ_lt fit))⟩

theorem stepLast_spec (ok : Bank w b a g s) (len : x.items.length < 2^b)
    (lives : Lives a s x) (ptr : s.regs 15 = .inl (a.addr h x.key)) :
    ∃ t n, n ≤ 19 ∧ Exec w stepLast s t n ∧ Bank w b a g t ∧
      t.regs 15 = .inl (nextLast a x.val) ∧ t.regs 16 = .inl (a.addr h x.key) ∧ t.mem = s.mem := by
  have ht := Rope.height_lt x len
  obtain ⟨d,u,inspect,seen⟩ := inspect_spec ok.arena len lives.1 ptr ok.init.setup ok.base
  have cur := (seen.regs 15 (by decide)).trans ptr
  have bound := Nat.lt_of_succ_lt (a.range (room_of_space ok.init.space) h ht x.key).2
  let v := d.set 16 (.inl (a.addr h x.key))
  have ready : Bank w b a g v := ok.frame seen.mem (by
    intro i hi
    simp [v,Data.set,show i ≠ 16 by omega,seen.regs i (by omega)])
  obtain ⟨n,hn,move⟩ := chooseLast_spec (x := x) ready ht seen.ptrs
  exact ⟨_,_,by omega,inspect.seq ((exec_copy cur bound).seq move),ready.frame rfl
    (fun i hi => by simp [Data.set,show i ≠ 15 by omega]),rfl,rfl,seen.mem⟩


theorem lastLeaf_spec (ok : Bank w b a g s) (len : x.items.length < 2^b)
    (lives : Lives a s x) (ptr : s.regs 15 = .inl (a.addr h x.key)) :
    ∃ t, ExecWithin w lastLeaf s t (21*(h+1)+2) ∧ Bank w b a g t ∧
      t.regs 16 = .inl (a.addr 0 x.val.last) ∧ t.mem = s.mem := by
  induction h generalizing s with
  | zero =>
    obtain ⟨v,n,le,step,ready,next,cur,mem⟩ := stepLast_spec ok len lives ptr
    obtain ⟨pos,fit⟩ := a.range (room_of_space ok.init.space) 0 (Rope.height_lt x len) x.key
    have hp := Nat.two_pow_pos w
    have yes := wordLt_eval hp (Nat.lt_of_succ_lt fit) ok.init.setup.zero ptr
    obtain ⟨r,good⟩ := x
    cases r
    have no := wordLt_eval hp hp ready.init.setup.zero next
    exact ⟨v,⟨n+2+2,by omega,.loop_iter (yes.trans (by simp [pos])) step
      (.loop_exit (no.trans (by simp)))⟩,ready,cur,mem⟩
  | succ h ih =>
    obtain ⟨v,n,le,step,ready,next,_,mem⟩ := stepLast_spec ok len lives ptr
    obtain ⟨pos,fit⟩ := a.range (room_of_space ok.init.space) _ (Rope.height_lt x len) x.key
    have yes := wordLt_eval (Nat.two_pow_pos w) (Nat.lt_of_succ_lt fit) ok.init.setup.zero ptr
    have tail (y : Tree α h) (inner : Lives a s y) (short : y.items.length ≤ x.items.length)
        (eq : nextLast a x.val = a.addr h y.key) (last : x.val.last = y.val.last) :
        ∃ t, ExecWithin w lastLeaf s t (21*(h+1+1)+2) ∧ Bank w b a g t ∧
          t.regs 16 = .inl (a.addr 0 x.val.last) ∧ t.mem = s.mem := by
      obtain ⟨t,⟨m,cost,run⟩,bank,result,same⟩ := ih ready (short.trans_lt len)
        (inner.frame (fun _ _ _ _ j _ _ => congrFun mem j)) (next.trans (congrArg Sum.inl eq))
      rw [last]
      exact ⟨t,⟨n+m+2,by omega,.loop_iter (yes.trans (by simp [pos])) step run⟩,
        bank,result,same.trans mem⟩
    obtain ⟨r,good⟩ := x
    cases r with
    | two _ _ _ _ r =>
      exact tail ⟨r,good.2.1⟩ lives.2.2
        (by simp [Tree.items,Raw.items]) rfl rfl
    | three _ _ _ _ _ r =>
      exact tail ⟨r,good.2.2.1⟩ lives.2.2.2
        (by simp [Tree.items,Raw.items]; omega) rfl rfl

end RAMLib.Algebraic.PathNode
