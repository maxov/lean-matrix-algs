import Algorithms.Machine.Record.Select
import Algorithms.Machine.Algebraic.Equality
import Algorithms.Matrix.Indexed.BoundaryLevel
import Algorithms.Matrix.Sparse.Theory.OwnerScan

/-! One pass over an owner array emits a row, column or unit value
for each present membership. The sentinel is the number of rows. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.Owner
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open Boundary COO.Layered
variable {m n w p q : ℕ} {s d : D} {o : Fin m → Option (Fin n)}

inductive Part where
  | row | col | unit

def Part.reg : Part → Reg
  | .row => 8
  | .col => 5
  | .unit => 11

def Part.value (c : Part) (i j : ℕ) : ℕ ⊕ ℝ :=
  match c with
  | .row => .inl i
  | .col => .inl j
  | .unit => .inr 1

def Part.entry (c : Part) (x : Fin n × Fin m) := c.value x.1.val x.2.val

def column (c : Part) (o : Fin m → Option (Fin n)) := (coordinates o).map c.entry

def selected (o : Fin m → Option (Fin n)) := (List.finRange m).filter (fun j => (o j).isSome)

theorem column_eq (c : Part) (o : Fin m → Option (Fin n)) :
    column c o = (selected o).map (fun j => c.value (key (o j)) j.val) := by
  unfold column selected coordinates
  induction List.finRange m with
  | nil => rfl
  | cons j l ih =>
    cases h : o j <;> simp [h,ih,Part.entry,key]

def read : Block :=
  .seq (loadAt 8 10 6 3) <| .seq (.op (.copy 5 3)) (.op (.alu .wordAdd 3 ![3,1]))

def gather (c : Part) : Block :=
  Record.select 3 2 4 1 [c.reg] read (.test .wordEq ![8,9])

structure Setup (m n : ℕ) (s : D) : Prop where
  one : s.regs 1 = .inl 1
  len : s.regs 2 = .inl m
  rows : s.regs 9 = .inl n
  unit : s.regs 11 = .inr 1

structure Reading (o : Fin m → Option (Fin n)) (p i : ℕ) (s : D) : Prop extends Setup m n s where
  index : s.regs 3 = .inl i
  base : s.regs 6 = .inl p
  keys : Keys s p o

theorem read_spec (c : Part) (i : Fin m) (h : Reading o p i.val d)
    (fit : p+m < 2^w) (small : n < 2^w) :
    ∃ e, ExecWithin w read d e 4 ∧ Reading o p (i.val+1) e ∧ e.regs 4 = d.regs 4 ∧
      e.mem = d.mem ∧ (Cond.test (M := real) .wordEq ![8,9]).eval w e = some (!(o i).isSome) ∧
      [c.reg].map e.regs = [c.value (key (o i)) i.val] := by
  have le := (key_le (o i)).trans_lt small
  have load := exec_loadWordAt (dst := 8) (tmp := 10) h.base h.index (by omega) le (h.keys i)
  let u := (d.set 10 (.inl (p+i.val))).set 8 (.inl (key (o i)))
  have copy := exec_copy (s := u) (dst := 5) (a := 3) (n := i.val) h.index
    (by omega : i.val < 2^w)
  let v := u.set 5 (.inl i.val)
  have inc := exec_wordAdd (x := v) (dst := 3) (a := 3) (b := 1) (u := i.val) (v := 1)
    h.index h.one (by omega : i.val+1 < 2^w)
  let e := v.set 3 (.inl (i.val+1))
  refine ⟨e,(load.seq (copy.seq inc)).within,⟨⟨h.one,h.len,h.rows,h.unit⟩,rfl,h.base,fun j => h.keys j⟩,rfl,rfl,
    (wordEq_eval (s := e) (a := 8) (b := 9) le small rfl h.rows).trans ?_,?_⟩
  · cases o i with
    | none => simp [key]
    | some j => simp [key,j.isLt.ne]
  cases c with
  | unit => exact congrArg List.singleton h.unit
  | _ => rfl


theorem gather_spec (c : Part) (setup : Setup m n s) (zero : s.regs 3 = .inl 0)
    (base : s.regs 6 = .inl p) (dest : s.regs 4 = .inl q) (keys : Keys s p o)
    (fit : p+m < 2^w) (small : n < 2^w) (room : q+(column c o).length < 2^w)
    (sep : p+m ≤ q ∨ q+(column c o).length ≤ p) :
    ∃ t, ExecWithin w (gather c) s t (m*10+2) ∧ Setup m n t ∧ t.regs 6 = .inl p ∧
      t.regs 4 = .inl (q+(column c o).length) ∧ OutputsSlice t.mem q (column c o) ∧
      ∀ j, j < q ∨ q+(column c o).length ≤ j → t.mem j = s.mem j := by
  rw [column_eq,List.length_map] at room sep
  have stable (j) (d e : D) (h : Reading o p j d)
      (regs : ∀ r, r ≠ 4 → e.regs r = d.regs r)
      (mem : ∀ u, u < q ∨ q+(selected o).length*1 ≤ u → e.mem u = d.mem u) :
      Reading o p j e :=
    ⟨⟨(regs 1 (by decide)).trans h.one,(regs 2 (by decide)).trans h.len,
      (regs 9 (by decide)).trans h.rows,(regs 11 (by decide)).trans h.unit⟩,
      (regs 3 (by decide)).trans h.index,(regs 6 (by decide)).trans h.base,
      fun i => (mem (p+i.val) (by omega)).trans (h.keys i)⟩
  obtain ⟨t,run,inv,cur,out,fr⟩ := Record.select_spec (body := read) (idx := 3) (len := 2)
    (ptr := 4) (one := 1) (is := [c.reg]) (drop := .test .wordEq ![8,9]) (b := 4)
    (fun i => (o i).isSome) (fun i => [c.value (key (o i)) i.val]) (fun _ => rfl)
    (by
      intro i _ x hx
      rw [List.mem_singleton.mp hx]
      cases c with
      | row => exact decide_eq_true ((key_le _).trans_lt small)
      | col => exact decide_eq_true (by omega : i.val < 2^w)
      | unit => rfl)
    (by decide) (by cases c <;> decide) (by omega) (by simpa [selected] using room)
    (Reading o p) (fun _ _ h => ⟨h.index,h.len,h.one⟩) ⟨setup,zero,base,keys⟩ dest stable (by
      intro i d h
      obtain ⟨e,step,next,ptr,mem,drop,val⟩ := read_spec c i h fit small
      exact ⟨e,step,next,ptr,mem,drop,fun _ => val⟩)
  rw [column_eq,List.length_map]
  simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_one,← List.map_eq_flatMap] at cur out fr
  exact ⟨t,run,inv.toSetup,inv.base,cur,out,fr⟩

end MatrixAlgorithms.Indexed.Owner
