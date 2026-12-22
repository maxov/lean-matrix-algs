import Algorithms.Foundations.Sequence.SelectedIndices
import Algorithms.Machine.Record.Writer
import Algorithms.Machine.Memory.Scratch
import Algorithms.Matrix.Indexed.Kernel
import Algorithms.Machine.Record.Select
import Algorithms.Machine.Algebraic.Equality

/-! Expand a sparse membership into a pair of adjacent rows. Skip
row zero. The two copies share a column and a source row index. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.PairRows
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {m n w p q r : ℕ} {s d : D} {xs : List (Fin n × Fin m)} {a b : ℝ}

inductive Part where
  | row | col | weight | key

def Part.regs : Part → List Reg
  | .row => [12,13]
  | .col => [9,9]
  | .weight => [14,15]
  | .key => [8,8]

def Part.pair (c : Part) (a b : ℝ) (x : Fin n × Fin m) : Cells :=
  match c with
  | .row => [.inl ((x.1.val-1)*2),.inl ((x.1.val-1)*2+1)]
  | .col => [.inl x.2.val,.inl x.2.val]
  | .weight => [.inr a,.inr b]
  | .key => [.inl x.1.val,.inl x.1.val]

def keep (x : Fin n × Fin m) := decide (x.1.val ≠ 0)

def column (c : Part) (a b : ℝ) (xs : List (Fin n × Fin m)) :=
  (xs.filter keep).flatMap (c.pair a b)

theorem column_length (c : Part) (a b : ℝ) (xs : List (Fin n × Fin m)) :
    (column c a b xs).length = (xs.filter keep).length*2 :=
  Record.cells_length _ (by intro x; cases c <;> rfl) _

structure Input (xs : List (Fin n × Fin m)) (p r : ℕ) (a b : ℝ) (s : D) : Prop where
  one : s.regs 1 = .inl 1
  len : s.regs 2 = .inl xs.length
  rows : s.regs 6 = .inl p
  cols : s.regs 7 = .inl r
  zero : s.regs 11 = .inl 0
  first : s.regs 14 = .inr a
  second : s.regs 15 = .inr b
  count : s.regs 16 = .inl ((xs.filter keep).length*2)
  rowAt : Kernel.Indices s p (Prod.fst ∘ xs.get)
  colAt : Kernel.Indices s r (Prod.snd ∘ xs.get)

structure Space (xs : List (Fin n × Fin m)) (p r lo hi w : ℕ) : Prop where
  small : 2*n < 2^w
  fit : m < 2^w
  cols : p+xs.length ≤ r
  endAt : r+xs.length < 2^w
  wide : hi < 2^w
  apart : r+xs.length ≤ lo ∨ hi ≤ p

def number : Block :=
  .seq (.op (.alu .wordSub 12 ![8,1])) <| .seq (.op (.alu .wordAdd 12 ![12,12]))
    (.op (.alu .wordAdd 13 ![12,1]))

def read : Block :=
  .seq (loadAt 8 10 6 3) <| .seq (loadAt 9 10 7 3) <|
    .seq (.op (.alu .wordAdd 3 ![3,1])) (.branch (.test .wordEq ![8,11]) .skip number)

def select (c : Part) : Block :=
  Record.select 3 2 4 1 c.regs read (.test .wordEq ![8,11])

theorem Input.preserve {t : D} (h : Input xs p r a b s)
    (regs : ∀ j : Reg, j ∈ [1,2,6,7,11,14,15,16] → t.regs j = s.regs j)
    (mem : ∀ j, p ≤ j → j < r+xs.length → t.mem j = s.mem j)
    (sep : p+xs.length ≤ r) : Input xs p r a b t :=
  ⟨(regs _ (by decide)).trans h.one,(regs _ (by decide)).trans h.len,
    (regs _ (by decide)).trans h.rows,(regs _ (by decide)).trans h.cols,
    (regs _ (by decide)).trans h.zero,(regs _ (by decide)).trans h.first,
    (regs _ (by decide)).trans h.second,(regs _ (by decide)).trans h.count,
    fun i => (mem _ (by omega) (by omega)).trans (h.rowAt i),
    fun i => (mem _ (by omega) (by omega)).trans (h.colAt i)⟩

variable {lo hi : ℕ}

theorem read_spec (c : Part) (space : Space xs p r lo hi w) (i : Fin xs.length)
    (h : Input xs p r a b d) (idx : d.regs 3 = .inl i.val) :
    ∃ e, ExecWithin w read d e 10 ∧ e.regs 3 = .inl (i.val+1) ∧ e.mem = d.mem ∧
      (Cond.test (M := real) .wordEq ![8,11]).eval w e = some (!keep (xs.get i)) ∧
      (keep (xs.get i) → c.regs.map e.regs = c.pair a b (xs.get i)) := by
  have small := space.small
  have fit := space.fit
  have sep := space.cols
  have last := space.endAt
  let j := (xs.get i).1.val
  let k := (xs.get i).2.val
  have bound : j < n := (xs.get i).1.isLt
  have lt : j < 2^w := by omega
  have row := exec_loadWordAt (dst := 8) (tmp := 10) h.rows idx (by omega) lt (h.rowAt i)
  let u := (d.set 10 (.inl (p+i.val))).set 8 (.inl j)
  have col := exec_loadWordAt (s := u) (base := 7) (index := 3) (dst := 9) (tmp := 10)
    (a := r) (i := i.val) h.cols idx (by omega) (show k < 2^w from (xs.get i).2.isLt.trans fit) (h.colAt i)
  let v := (u.set 10 (.inl (r+i.val))).set 9 (.inl k)
  have inc := exec_wordAdd (x := v) (dst := 3) (a := 3) (b := 1) (u := i.val) (v := 1)
    idx h.one (by omega : i.val+1 < 2^w)
  let z := v.set 3 (.inl (i.val+1))
  have test := wordEq_eval (s := z) (a := 8) (b := 11) lt (by omega : 0 < 2^w) rfl h.zero
  by_cases zero : j = 0
  · refine ⟨z,?_,rfl,rfl,test.trans ?_,?_⟩
    · exact (row.seq (col.seq (inc.seq (Cslib.Program.Exec.branch_pos
        (test.trans (by simp [zero])) Cslib.Program.Exec.skip)))).within.mono (by decide)
    · simp [keep,j]
    · change decide (j ≠ 0) → _
      simp [zero]
  have sub := exec_wordSub (s := z) (dst := 12) (a := 8) (b := 1) rfl h.one lt (by omega : 1 ≤ j)
  let y := z.set 12 (.inl (j-1))
  have dbl := exec_wordAdd (x := y) (dst := 12) (a := 12) (b := 12) rfl rfl
    (by omega : j-1+(j-1) < 2^w)
  let l := y.set 12 (.inl (j-1+(j-1)))
  have add := exec_wordAdd (x := l) (dst := 13) (a := 12) (b := 1) rfl h.one
    (by omega : j-1+(j-1)+1 < 2^w)
  let e := l.set 13 (.inl (j-1+(j-1)+1))
  have go : Exec w number z e 3 := sub.seq (dbl.seq add)
  refine ⟨e,(row.seq (col.seq (inc.seq (Cslib.Program.Exec.branch_neg
    (test.trans (by simp [zero])) go)))).within,rfl,rfl,?_,?_⟩
  · exact (wordEq_eval (s := e) (a := 8) (b := 11) lt (by omega : 0 < 2^w) rfl h.zero).trans
      (by simp [keep,j])
  intro _
  cases c with
  | row => simp only [Part.pair,mul_two]; rfl
  | weight => exact congrArg₂ List.cons h.first (congrArg List.singleton h.second)
  | _ => rfl

theorem Part.valid (c : Part) (a b : ℝ) (x : Fin n × Fin m)
    (small : 2*n < 2^w) (fit : m < 2^w) : Record.Valid w (c.pair a b x) := by
  have := x.1.isLt
  have := x.2.isLt
  intro y mem
  cases c <;> simp only [Part.pair,List.mem_cons,List.not_mem_nil,or_false] at mem <;>
    rcases mem with rfl|rfl <;> first | rfl | exact decide_eq_true (by omega)

theorem Input.stable {t : D} (space : Space xs p r lo hi w) (h : Input xs p r a b s)
    (reg : ∀ j : Reg, j ≠ 4 → t.regs j = s.regs j)
    (mem : ∀ j, j < lo ∨ hi ≤ j → t.mem j = s.mem j) : Input xs p r a b t := by
  have := space.apart
  exact h.preserve (fun j hj => reg j (by rintro rfl; simp at hj))
    (fun j _ _ => mem j (by omega)) space.cols

def gather (c : Part) : Block := .seq (.op (.const 3 (.word 0))) (select c)

theorem gather_spec (c : Part) (space : Space xs p r lo hi w) :
    Record.Writer w 4 lo hi (Input xs p r a b) (gather c) (column c a b xs)
      (1+(xs.length*18+2)) := by
  intro q s low room h dest
  have last := space.endAt
  have wide := space.wide
  have fit : xs.length < 2^w := by omega
  have width : c.regs.length = 2 := by cases c <;> rfl
  let take := keep ∘ xs.get
  let pairs := c.pair a b ∘ xs.get
  have count : ((List.finRange xs.length).filter take).length = (xs.filter keep).length :=
    Sequence.selected_length xs keep
  have bound := room
  rw [column_length] at bound
  let I (i : ℕ) (d : D) := Input xs p r a b d ∧ d.regs 3 = .inl i
  have init := exec_word (s := s) (dst := 3) (by omega : 0 < 2^w)
  let d := s.set 3 (.inl 0)
  have start : I 0 d := ⟨⟨h.one,h.len,h.rows,h.cols,h.zero,h.first,h.second,h.count,h.rowAt,h.colAt⟩,rfl⟩
  obtain ⟨t,run,ok,cur,out,fr⟩ := Record.select_spec (body := read) (idx := 3) (len := 2)
    (ptr := 4) (one := 1) (is := c.regs) (drop := .test .wordEq ![8,11]) (b := 10)
    take pairs (by intro i; cases c <;> rfl) (fun i _ => c.valid a b (xs.get i) space.small space.fit)
    (by decide) (by cases c <;> decide) fit (by rw [width,count]; omega)
    I (fun _ _ h => ⟨h.2,h.1.len,h.1.one⟩) start (show d.regs 4 = .inl q from dest) (by
      intro i d e h reg mem
      rw [width,count] at mem
      exact ⟨h.1.stable space reg (fun j hj => mem j (by omega)),(reg 3 (by decide)).trans h.2⟩) (by
      intro i d h
      obtain ⟨e,go,idx,mem,drop,regs⟩ := read_spec c space i h.1 h.2
      refine ⟨e,go,⟨h.1.preserve ?_ (fun j _ _ => congrFun mem _) space.cols,idx⟩,
        Frame.saved go 4 (by decide),mem,drop,regs⟩
      intro j hj
      apply Frame.saved go
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have vals : column c a b xs = ((List.finRange xs.length).filter take).flatMap pairs :=
    Sequence.selected_records xs keep (c.pair a b) pairs (fun _ _ => rfl)
  rw [width] at run cur fr
  rw [count] at cur fr
  rw [← vals] at out
  rw [← column_length c a b xs] at cur fr
  exact ⟨t,init.within.seq run,ok.1,cur,out,fr⟩

end MatrixAlgorithms.Indexed.PairRows
