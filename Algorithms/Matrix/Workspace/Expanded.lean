import Algorithms.Machine.Algebraic.Winner
import Algorithms.Matrix.Indexed.ScatterBuffer
import Algorithms.Matrix.Indexed.GatherScatter
import Algorithms.Matrix.Workspace.Report

/-! A scalar and a mask accompany an indexed vector. Keep the scatter
parameters after the workspace while solving, then assemble the report
after those parameters. The destination can exceed one page. -/
noncomputable section
namespace MatrixAlgorithms.Workspace.Expanded
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers Kernel
variable {a m n k w : ℕ} {d : D} {f : Fin k → Fin n} {c : ℝ}

def params (f : Fin k → Fin n) (c : ℝ) : Cells :=
  .inl n :: .inr c :: indexEnc.encode (indices f)

def start (a : ℕ) := 64+32*a

def offset (a k : ℕ) := start a+3+k

def limit (a k m n : ℕ) := offset a k+2+m+1+n

def setup : Block :=
  .seq (.op (.alu .wordSub 21 ![19,18])) <| .seq (.op (.alu .wordAdd 12 ![20,21])) <|
  .seq (Record.read 12 1 [14,7,22]) <| .seq (.op (.alu .wordAdd 15 ![12,2])) <|
  .seq (.op (.alu .wordAdd 15 ![15,16])) <| .seq (.op (.const 21 (.word 3)))
    (.op (.alu .wordAdd 15 ![15,21]))

theorem setup_spec (head : Bounds d k) (len : d.regs 16 = .inl m)
    (lo : d.regs 18 = .inl (base a 0)) (next : d.regs 19 = .inl (base a 1))
    (last : d.regs 20 = .inl (base a 31))
    (data : OutputsSlice d.mem (start a) (params f c)) (fit : limit a k m n < 2^w) :
    ∃ e, Exec w setup d e 12 ∧ e.regs 7 = .inr c ∧ e.regs 12 = .inl (start a+3) ∧
      e.regs 14 = .inl n ∧ e.regs 15 = .inl (offset a k+2+m+1) ∧
      Indices e (start a+3) f ∧ e.mem = d.mem := by
  unfold limit offset at fit
  have h0 : base a 0 = 64 := by simp [base]
  have h1 : base a 1 = 64+a := by simp [base]
  have h31 : base a 31 = 64+31*a := rfl
  have bound : 64+32*a < 2^w := by unfold start at fit; omega
  have sub := exec_wordSub (dst := 21) next lo (by omega : base a 1 < 2^w) (by omega)
  rw [show base a 1-base a 0 = a by omega] at sub
  let u := d.set 21 (.inl a)
  have add := exec_wordAdd (x := u) (dst := 12) (a := 20) (b := 21) last rfl
    (by omega : base a 31+a < 2^w)
  rw [show base a 31+a = start a by unfold start; omega] at add
  let v := u.set 12 (.inl (start a))
  rw [params,index_cells] at data
  obtain ⟨hdr,keys⟩ := Record.unpack (s := v) (args := [.inl n,.inr c,.inl k])
    (tail := List.ofFn (fun i => Sum.inl (β := ℝ) (f i).val)) (p := start a) data
  obtain ⟨t,read,ptr,vals,keep,mem⟩ := Record.read_spec (s := v) (ptr := 12) (one := 1)
    [14,7,22] (p := start a) rfl head.one (by decide) (by decide) (by decide) (by decide)
    (by simp; omega : start a+([14,7,22] : List Reg).length < 2^w) rfl hdr
    (by simp [Record.Valid,admissible]; omega)
  simp only [List.map_cons,List.map_nil,List.cons.injEq,List.length_cons,List.length_nil] at vals ptr
  obtain ⟨rows,rate,_⟩ := vals
  have pos := exec_wordAdd (dst := 15) ptr ((keep 2 (by decide) (by decide)).trans head.len)
    (by omega : start a+3+k < 2^w)
  let y := t.set 15 (.inl (offset a k))
  have mask := exec_wordAdd (x := y) (dst := 15) (a := 15) (b := 16) rfl
    ((keep 16 (by decide) (by decide)).trans len) (by unfold offset; omega : offset a k+m < 2^w)
  let z := y.set 15 (.inl (offset a k+m))
  have const := exec_word (s := z) (dst := 21) (by omega : 3 < 2^w)
  have dest := exec_wordAdd (x := z.set 21 (.inl 3)) (dst := 15) (a := 15) (b := 21) rfl rfl
    (by unfold offset; omega : offset a k+m+3 < 2^w)
  refine ⟨_,sub.seq (add.seq (read.seq (pos.seq (mask.seq (const.seq dest))))),
    rate,ptr,rows,congrArg Sum.inl (by omega : offset a k+m+3 = offset a k+2+m+1),?_,mem⟩
  intro i
  refine (congrFun mem _).trans ?_
  simpa using keys i.val (by simp)

variable {x : Vec m} {y : Vec k} {b : ℝ} {p q : ℕ}

def finish : Block :=
  .seq (.op (.copy 2 16)) <| .seq (.op (.copy 6 14)) <| .seq (.op (.copy 7 17)) reportBlock

theorem finish_spec {z : Vec n}
    (one : d.regs 1 = .inl 1) (addr : d.regs 4 = .inl (q+2+m+1))
    (src : d.regs 5 = .inl p) (rows : d.regs 14 = .inl n)
    (len : d.regs 16 = .inl m) (tag : d.regs 17 = .inr b)
    (xs : Holds d p x) (zs : Holds d (q+2+m+1) z)
    (gap : p+m ≤ q+2) (fit : q+2+m+1+n < 2^w) :
    ∃ t, ExecWithin w finish d t (3+(10+7*m)) ∧
      slice 4 reportEnc w (b,List.ofFn x,List.ofFn z) t := by
  have size := exec_copy (dst := 2) len (by omega : m < 2^w)
  let u := d.set 2 (.inl m)
  have num := exec_copy (s := u) (dst := 6) (a := 14) rows (by omega : n < 2^w)
  let e := u.set 6 (.inl n)
  have bit := exec_realCopy (s := e) (b := 7) (a := 17) (w := w) (u := b) tag
  obtain ⟨t,go,out,_⟩ := reportBlock_spec (d := e.set 7 (.inr b)) (v := q)
    (x := x) (y := z) (c := b) (l := p) ⟨one,rfl⟩ addr src rfl rfl xs zs gap fit
  exact ⟨t,(size.within.seq (num.within.seq (bit.within.seq go))).mono (by omega),out⟩

def block : Block := .seq setup (.seq scaleScatter finish)

theorem block_spec (head : Bounds d k) (src : d.regs 4 = .inl q) (mask : d.regs 5 = .inl p)
    (len : d.regs 16 = .inl m) (tag : d.regs 17 = .inr b)
    (lo : d.regs 18 = .inl (base a 0)) (next : d.regs 19 = .inl (base a 1))
    (last : d.regs 20 = .inl (base a 31))
    (xs : Holds d p x) (ys : Holds d q y)
    (data : OutputsSlice d.mem (start a) (params f c)) (sep : p+m ≤ q)
    (gap : q+k ≤ start a) (fit : limit a k m n < 2^w) :
    ∃ t, ExecWithin w block d t (12+((4*n+19*k+14)+(3+(10+7*m)))) ∧
      slice 4 reportEnc w (b,List.ofFn x,List.ofFn (scattered f (c • y) 0)) t := by
  obtain ⟨u,init,rate,keys,rows,dest,ids,mem⟩ := setup_spec head len lo next last data fit
  have size := fit
  unfold limit offset at size
  obtain ⟨v,scatter,out,addr,rest⟩ := scaleScatter_spec (x := y)
    ⟨(Frame.saved init.within 1 (by decide)).trans head.one,
      (Frame.saved init.within 2 (by decide)).trans head.len⟩
    ((Frame.saved init.within 4 (by decide)).trans src) rate keys rows dest
    (fun j => (congrFun mem _).trans (ys j)) ids fit (by omega) (by omega)
    (.inl (by unfold offset; omega)) (.inl (by unfold offset; omega)) (.inl (by omega))
  have full : Exec w (.seq setup scaleScatter) d v (12+(4*n+19*k+14)) := init.seq scatter
  obtain ⟨t,go,report⟩ := finish_spec (x := x) (z := scattered f (c • y) 0)
    ((Frame.saved full.within 1 (by decide)).trans head.one) addr
    ((Frame.saved full.within 5 (by decide)).trans mask)
    ((Frame.saved scatter.within 14 (by decide)).trans rows)
    ((Frame.saved full.within 16 (by decide)).trans len)
    ((Frame.saved full.within 17 (by decide)).trans tag)
    (fun j => (rest _ (.inl (by omega)) (.inl (by unfold offset; omega))).trans
      ((congrFun mem _).trans (xs j))) out (by unfold offset; omega) fit
  exact ⟨t,init.within.seq (scatter.within.seq go),report⟩

variable {s : Machine} {i j : Page} {u v z : Slot}

def args (u v z : Slot) (i j : Page) : List (Reg × Slot) :=
  [(1,33),(2,v),(4,slot j),(5,slot i),(16,u),(17,z),(18,slot 0),(19,slot 1),(20,slot 31)]

def report (u v z : Slot) (i j : Page) : Program :=
  invokeWith (args u v z i j) block

theorem report_spec (h : Ready w a s) (len : get s u = .inl m) (count : get s v = .inl k)
    (tag : get s z = .inr b) (mask : Stored a s i x) (src : Stored a s j y) (sep : i < j)
    (data : OutputsSlice s.mem (start a) (params f c)) (fit : limit a k m n < 2^w) :
    ∃ t, ExecWithin w (report u v z i j) s t (48+7*m+19*k+4*n) ∧
      slice 4 reportEnc w (b,List.ofFn x,List.ofFn (scattered f (c • y) 0)) t := by
  obtain ⟨t,run,_,out⟩ := invokeWith_spec (r := 24)
    (P := slice 4 reportEnc w (b,List.ofFn x,List.ofFn (scattered f (c • y) 0)))
    (args := args u v z i j) (body := block) (cost := 12+((4*n+19*k+14)+(3+(10+7*m))))
    h.valid (by simp [args]) (by
      intro d mem setup
      change (args u v z i j).map (fun r => d.regs r.1) = (args u v z i j).map (fun r => get s r.2) at setup
      simp only [args,List.map_cons,List.map_nil,List.cons.injEq,h.one,h.ptr,len,count,tag] at setup
      obtain ⟨one,num,srcAt,left,dim,flag,lo,next,last,_⟩ := setup
      have gap := Nat.mul_le_mul_right a j.isLt
      rw [Nat.succ_mul] at gap
      have := mask.size
      have := src.size
      have := apart a sep
      exact block_spec (d := d) (x := x) (y := y) ⟨one,num⟩ srcAt left dim flag lo next last
        (fun i => (congrFun mem _).trans (mask.data i))
        (fun i => (congrFun mem _).trans (src.data i)) (by rw [mem]; exact data)
        (by omega) (by unfold base start; omega) fit)
  exact ⟨_,run.mono (by simp only [args,List.length_cons,List.length_nil]; omega),out⟩

end MatrixAlgorithms.Workspace.Expanded
