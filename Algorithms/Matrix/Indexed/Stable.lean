import Algorithms.Machine.Record.Transform
import Algorithms.Machine.Record.Build
import Algorithms.Machine.Memory.Scratch
import Algorithms.Machine.Algebraic.Order
import Algorithms.Matrix.Core.Memory

/-! Stable partition of a vertex list by a field mask. The two
passes only need mask entries for the keys that occur in the list. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.Stable
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {V : Type} {n a p q w stop : ℕ} {s : D}
    (e : V ≃ Fin n) (mark : V → Bool) (xs : List V)

def cell (x : V) : Cells := [.inl (e x).val]
def keys := xs.flatMap (cell e)

theorem keys_length : (keys e xs).length = xs.length := by
  rw [keys,Record.cells_length (n := 1) _ (fun _ => rfl),Nat.mul_one]

structure Mask (a : ℕ) (s : D) : Prop where
  one : s.regs 1 = .inl 1
  base : s.regs 6 = .inl a
  zero : s.regs 11 = .inr 0
  data : ∀ x ∈ xs, ∃ v : ℝ, s.mem (a+(e x).val) = .inr v ∧ decide (0 < v) = mark x

def emitIf (b : Bool) : Block :=
  let test := Cond.test (M := real) .lt ![11,9]
  let write := Record.emit 5 1 [8]
  if b then .branch test write .skip else .branch test .skip write

def step (b : Bool) : Block :=
  .seq (Record.read 3 1 [8]) (.seq (loadAt 9 10 6 8) (emitIf b))

def pick (b : Bool) (x : V) : Cells := if mark x = b then cell e x else []

theorem emitIf_spec (b : Bool) {x : V} {v : ℝ} (one : s.regs 1 = .inl 1)
    (out : s.regs 5 = .inl q) (idx : s.regs 8 = .inl (e x).val)
    (zero : s.regs 11 = .inr 0) (val : s.regs 9 = .inr v)
    (test : decide (0 < v) = mark x) (fit : n < 2^w)
    (room : q+(pick e mark b x).length < 2^w) :
    ∃ t, ExecWithin w (emitIf b) s t 4 ∧ t.regs 5 = .inl (q+(pick e mark b x).length) ∧
      OutputsSlice t.mem q (pick e mark b x) ∧
      ∀ j, j < q ∨ q+(pick e mark b x).length ≤ j → t.mem j = s.mem j := by
  have h := (lt_eval w zero val).trans (congrArg some test)
  unfold pick at room ⊢
  split
  next eq =>
    rw [eq] at h
    simp only [eq,ite_true] at room
    obtain ⟨t,run,dst,out,_,fr⟩ := Record.emit_spec (w := w) [8] out one (by decide) (by decide) room
      (vs := cell e x) (by simp [idx,cell])
      (by simp [cell,Record.Valid,admissible]; omega)
    refine ⟨t,?_,dst,out.slice,fr⟩
    cases b
    · exact ⟨_,by simp,Cslib.Program.Exec.branch_neg h run⟩
    exact ⟨_,by simp,Cslib.Program.Exec.branch_pos h run⟩
  next ne =>
    refine ⟨s,?_,out,by simp [OutputsSlice],fun _ _ => rfl⟩
    cases b
    · rw [show mark x = true by simp_all] at h
      exact ⟨1,by decide,.branch_pos (n := 0) h .skip⟩
    rw [show mark x = false by simp_all] at h
    exact ⟨2,by decide,.branch_neg (n := 0) h .skip⟩

def select (b : Bool) : Block := .loop (belowLength 3 7) (step b)

def side (b : Bool) := xs.filter (fun x => mark x == b)

theorem picked (b : Bool) : xs.flatMap (pick e mark b) = keys e (side mark xs b) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases eq : mark x = b <;> simp [pick,eq,side,keys] at ih ⊢ <;> exact ih

theorem select_spec (b : Bool) (mask : Mask e mark xs a s)
    (cur : s.regs 3 = .inl p) (limit : s.regs 7 = .inl (p+xs.length)) (dst : s.regs 5 = .inl q)
    (maskFit : a+n ≤ q) (fit : p+xs.length < 2^w) (room : q+(side mark xs b).length < 2^w)
    (sep : p+xs.length ≤ q ∨ q+(side mark xs b).length ≤ p)
    (input : OutputsSlice s.mem p (keys e xs)) :
    ∃ t, ExecWithin w (select b) s t (xs.length*10+2) ∧ Mask e mark xs a t ∧
      t.regs 3 = .inl (p+xs.length) ∧ t.regs 7 = .inl (p+xs.length) ∧
      t.regs 5 = .inl (q+(side mark xs b).length) ∧
      OutputsSlice t.mem q (keys e (side mark xs b)) ∧
      ∀ j, j < q ∨ q+(side mark xs b).length ≤ j → t.mem j = s.mem j := by
  have len : (xs.flatMap (pick e mark b)).length = (side mark xs b).length := by
    rw [picked,keys_length]
  let I := Mask e mark xs a
  have small : n < 2^w := by omega
  obtain ⟨t,go,h,last,endAt,pos,data,rest⟩ := Record.transformCost_spec
    (src := 3) (last := 7) (dst := 5) (body := step b) (xs := xs) (p := p) (q := q)
    (fun _ => 8) (cell e) (pick e mark b) (fun _ => Nat.zero_lt_succ _) I (by
      rintro x hx i j d mh here fin out low bound space _ packed
      obtain ⟨v,stored,agree⟩ := mh.data x hx
      obtain ⟨u,read,next,vals,k,mem⟩ := Record.read_spec (ptr := 3) (one := 1) [8]
        here mh.one (by decide) (by decide) (by decide) (by decide) (bound.trans_lt fit)
        (vs := cell e x) rfl ⟨(outputsSlice_cons.mp packed).1,trivial⟩
        (by simp [Record.Valid,cell,admissible]; omega)
      simp only [List.map_cons,List.map_nil,cell,List.cons.injEq] at vals
      have load := exec_loadFieldAt (s := u) (base := 6) (index := 8) (dst := 9) (tmp := 10)
        ((k _ (by decide) (by decide)).trans mh.base) vals.1
        (by omega : a+(e x).val < 2^w) ((congrFun mem _).trans stored)
      let z := (u.set 10 (.inl (a+(e x).val))).set 9 (.inr v)
      obtain ⟨d',run,ptr,arr,fr⟩ := emitIf_spec (s := z) e mark b
        ((k 1 (by decide) (by decide)).trans mh.one) ((k 5 (by decide) (by decide)).trans out)
        vals.1 ((k 11 (by decide) (by decide)).trans mh.zero) rfl agree small space
      have stepRun : ExecWithin w (step b) d d' 8 := read.within.seq (load.within.seq run)
      have keep (r : Fin 24) (safe : (step b).ops.all (fun op => decide (Frame.destination op ≠ some r))) :=
        Frame.saved stepRun r safe
      refine ⟨d',stepRun,⟨(keep 1 (by cases b <;> rfl)).trans mh.one,
        (keep 6 (by cases b <;> rfl)).trans mh.base,(keep 11 (by cases b <;> rfl)).trans mh.zero,?_⟩,
        (Frame.saved run 3 (by cases b <;> rfl)).trans next,(keep 7 (by cases b <;> rfl)).trans fin,
        ptr,arr,fun u h => (fr u h).trans (congrFun mem _)⟩
      intro y hy
      obtain ⟨v',old,ok⟩ := mh.data y hy
      exact ⟨v',(fr _ (.inl (by omega))).trans ((congrFun mem _).trans old),ok⟩)
    fit (by rw [len]; exact room) (by rw [show xs.flatMap (cell e) = keys e xs from rfl,keys_length])
    (by rw [len]; exact sep) mask cur limit dst input
  rw [len] at pos rest
  rw [Record.sum_fixed] at go
  rw [picked] at data
  exact ⟨_,go,h,last,endAt,pos,data,rest⟩

theorem side_length : (side mark xs true).length + (side mark xs false).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold side at *
    cases eq : mark x <;> simp [eq] at ih ⊢ <;> omega

def splitKeys : Block :=
  .seq (.op (.copy 12 3)) <| .seq (select true) <|
  .seq (.op (.copy 13 5)) <| .seq (.op (.copy 3 12)) (select false)

theorem split_spec (mask : Mask e mark xs a s)
    (cur : s.regs 3 = .inl p) (limit : s.regs 7 = .inl (p+xs.length)) (dst : s.regs 5 = .inl q)
    (maskFit : a+n ≤ q) (fit : p+xs.length < 2^w) (room : q+xs.length < 2^w)
    (sep : p+xs.length ≤ q ∨ q+xs.length ≤ p)
    (input : OutputsSlice s.mem p (keys e xs)) :
    let l := side mark xs true
    let r := side mark xs false
    ∃ t, ExecWithin w splitKeys s t (xs.length*20+7) ∧ Mask e mark xs a t ∧
      t.regs 13 = .inl (q+l.length) ∧
      t.regs 5 = .inl (q+xs.length) ∧ OutputsSlice t.mem q (keys e l ++ keys e r) ∧
      ∀ j, j < q ∨ q+xs.length ≤ j → t.mem j = s.mem j := by
  intro l r
  have len : l.length+r.length = xs.length := side_length mark xs
  have save := exec_copy (dst := 12) cur (by omega : p < 2^w)
  let d := s.set 12 (.inl p)
  obtain ⟨u,left,h,_,fin,mid,out,rest⟩ := select_spec (s := d) e mark xs true
    ⟨mask.one,mask.base,mask.zero,mask.data⟩ cur limit dst maskFit fit
    (by change q+l.length < _; omega) (by change _ ∨ q+l.length ≤ _; omega) input
  have addr : u.regs 12 = .inl p := Frame.saved left 12 (by decide)
  have splitAt := exec_copy (dst := 13) mid (by omega : q+l.length < 2^w)
  let v := u.set 13 (.inl (q+l.length))
  have reset := exec_copy (s := v) (a := 12) (n := p) (dst := 3) addr (by omega : p < 2^w)
  let z := v.set 3 (.inl p)
  change ∀ j, j < q ∨ q+l.length ≤ j → _ at rest
  obtain ⟨t,right,ok,_,_,stop,tail,fr⟩ := select_spec (s := z) (p := p) (q := q+l.length)
    e mark xs false ⟨h.one,h.base,h.zero,h.data⟩ rfl fin mid (by omega) fit
    (by change q+l.length+r.length < _; omega) (by change _ ∨ q+l.length+r.length ≤ _; omega)
    (Record.keepSlice input (by
      intro j lo hi
      rw [keys_length] at hi
      exact rest j (by omega)))
  change t.regs 5 = .inl (q+l.length+r.length) at stop
  rw [Nat.add_assoc,len] at stop
  change ∀ j, j < q+l.length ∨ q+l.length+r.length ≤ j → _ at fr
  refine ⟨t,(save.within.seq (left.seq (splitAt.within.seq (reset.within.seq right)))).mono
    (by omega),ok,Frame.saved right 13 (by decide),stop,
    joinSlices (Record.keepSlice out ?_) ?_,?_⟩
  · intro j _ hi
    rw [keys_length] at hi
    exact fr j (.inl hi)
  · rw [keys_length]; exact tail
  intro j hj
  exact (fr j (by omega)).trans (rest j (by omega))

end MatrixAlgorithms.Indexed.Stable
