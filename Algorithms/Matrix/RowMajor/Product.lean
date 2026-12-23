import Algorithms.Matrix.RowMajor.ProductKernel
import Algorithms.Matrix.RowMajor.Output
import Computation.RAM.AccessSet

/-! Rectangular matrix multiplication on two consecutive row-major tables.
The output is another table and no input cell is overwritten. -/
namespace MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

def Product.right (a : Product) : Table := ⟨a.n,a.k,a.B⟩

def productEnc : ValueEncoding real Product :=
  (encProd tableEnc tableEnc).comap (fun a => (a.toTable,a.right)) (by
    rintro ⟨a,k,B⟩ ⟨c,l,D⟩ h
    obtain ⟨rfl,eq⟩ := Prod.mk.inj h
    simp [Product.right] at eq
    obtain ⟨rfl,eq⟩ := eq
    simp_all)

instance instRealEncodableProduct : RealEncodable Product := ⟨productEnc⟩

namespace Product
variable {w : ℕ} {s : D} {a : Product}

def base (a : Product) := 3+a.m*a.n+3
def dest (a : Product) := a.base + a.n*a.k

theorem length (a : Product) : (productEnc.encode a).length = a.dest := by
  change (tableEnc.encode a.toTable ++ tableEnc.encode a.right).length = _
  rw [List.length_append,table_length,table_length]
  simp [right,dest,base,add_assoc]

def locate : Block :=
  .seq tableHeader <| .seq (.op (.load 13 0)) <| .seq (.op (.load 12 1)) <|
  .seq (.op (.alu .wordAdd 14 ![5,1])) <| .seq (.op (.load 14 14)) <|
  .seq (.op (.alu .wordAdd 6 ![5,4])) <| .seq (.op (.alu .wordMul 16 ![12,14])) <|
  .seq (.op (.alu .wordAdd 16 ![6,16])) <| .seq (.op (.alu .wordAdd 5 ![4,0])) <|
  .seq (.op (.alu .wordAdd 4 ![16,0])) (.op (.alu .wordMul 2 ![13,14]))

structure Layout (a : Product) (d : D) : Prop extends Bounds d (a.m*a.k) where
  zero : d.regs 0 = .inl 0
  out : d.regs 4 = .inl a.dest
  left : d.regs 5 = .inl 3
  right : d.regs 6 = .inl a.base
  inner : d.regs 12 = .inl a.n
  rows : d.regs 13 = .inl a.m
  cols : d.regs 14 = .inl a.k
  ret : d.regs 16 = .inl a.dest

theorem locate_spec (zero : s.regs 0 = .inl 0) (left : Stored s 0 a.toTable)
    (right : Stored s (3+a.m*a.n) a.right) (hm : a.m < 2^w) (hn : a.n < 2^w)
    (hk : a.k < 2^w) (room : a.dest+3+a.m*a.k < 2^w) :
    ∃ d, Exec w locate s d 15 ∧ Layout a d ∧ d.mem = s.mem := by
  have endB : a.dest = a.base+a.n*a.k := rfl
  have beginB : a.base = 3+a.m*a.n+3 := rfl
  obtain ⟨d,start,h,mem⟩ := header_spec zero left (by omega : 3+a.m*a.n < 2^w)
  unfold locate
  refine ⟨_, thenDo 10 start <|
    thenDo 9 (exec_read h.zero ((congrFun mem _).trans left.rows) (Nat.two_pow_pos w)
      (decide_eq_true hm)) <|
    thenDo 8 (exec_read (a := 1) (by exact h.one) ((congrFun mem _).trans left.cols)
      (by omega) (decide_eq_true hn)) <|
    thenDo 7 (exec_wordAdd (u := 3+a.m*a.n) (v := 1) (by exact h.next) (by exact h.one) (by omega)) <|
    thenDo 6 (exec_read (a := 3+a.m*a.n+1) (v := .inl a.k) rfl
      ((congrFun mem _).trans right.cols) (by omega) (decide_eq_true hk)) <|
    thenDo 5 (exec_wordAdd (u := 3+a.m*a.n) (v := 3) (by exact h.next) (by exact h.first) (by omega)) <|
    thenDo 4 (exec_wordMul (i := a.n) (j := a.k) rfl rfl hn hk (by omega)) <|
    thenDo 3 (exec_wordAdd (u := a.base) (v := a.n*a.k) rfl rfl (by omega)) <|
    thenDo 2 (exec_wordAdd (u := 3) (v := 0) (by exact h.first) (by exact h.zero) (by omega)) <|
    thenDo 1 (exec_wordAdd (u := a.dest) (v := 0) rfl (by exact h.zero) (by omega))
      (exec_wordMul (i := a.m) (j := a.k) rfl rfl hm hk (by omega)),
    ⟨⟨h.one,rfl⟩,h.zero,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,mem⟩

def setup : Block :=
  .seq locate <| .seq writeHeader <| .seq (.op (.alu .wordAdd 17 ![14,0])) <|
  .seq (.op (.alu .wordAdd 13 ![4,0])) <| .seq (.op (.alu .wordAdd 14 ![2,0]))
    (.op (.alu .wordMul 2 ![2,12]))

theorem setup_spec (zero : s.regs 0 = .inl 0) (left : Stored s 0 a.toTable)
    (right : Stored s (3+a.m*a.n) a.right) (hm : a.m < 2^w) (hn : a.n < 2^w)
    (hk : a.k < 2^w) (room : a.dest+3+a.m*a.k < 2^w) (fit : a.m*a.k*a.n < 2^w) :
    ∃ d, Exec w setup s d 25 ∧ Pointers d 3 a.base (a.dest+3) a.m a.n a.k ∧
      d.regs 13 = .inl (a.dest+3) ∧ d.regs 14 = .inl (a.m*a.k) ∧ d.regs 16 = .inl a.dest ∧
      Output d a.dest a.m a.k ∧ Outside s d a.dest 3 ∧
      Writes w setup s a.dest 3 := by
  obtain ⟨d,start,h,mem⟩ := locate_spec zero left right hm hn hk room
  obtain ⟨e,header,out,keep,rest⟩ := writeHeader_spec h.toBounds h.out h.rows h.cols hm hk room
  have z := (keep 0 (by decide)).trans h.zero
  have len := (keep 2 (by decide)).trans h.len
  unfold setup
  refine ⟨_,thenDo 10 start <| thenDo 4 header <|
    thenDo 3 (exec_wordAdd ((keep 14 (by decide)).trans h.cols) z (by omega)) <|
    thenDo 2 (exec_wordAdd (u := a.dest+3) (v := 0) (by exact out.base) (by exact z) (by omega)) <|
    thenDo 1 (exec_wordAdd (u := a.m*a.k) (v := 0) (by exact len) (by exact z) (by omega))
      (exec_wordMul (i := a.m*a.k) (j := a.n) (by exact len)
        (by exact (keep 12 (by decide)).trans h.inner) (by omega) hn fit),
    ⟨⟨(keep 1 (by decide)).trans h.one,rfl⟩,out.base,(keep 5 (by decide)).trans h.left,
      (keep 6 (by decide)).trans h.right,(keep 12 (by decide)).trans h.inner,rfl⟩,
    rfl,rfl,(keep 16 (by decide)).trans h.ret,
    ⟨out.rows,out.cols,out.len,out.base⟩,fun i hi => (rest i hi).trans (congrFun mem i),?_⟩
  exact AtOps.seq start.within (WritesIn.read (by decide))
    (AtOps.seq header.within (writeHeader_writes h.toBounds h.out h.rows h.cols hm hk room)
      (WritesIn.read (by decide)))

def program : Block := .seq setup (zeroScatter term)

/-- The iteration count and the end of the result buffer must both fit.
The table widths are independently checked even for empty input arrays. -/
def ready : Rep real 24 Product := fun w a s =>
  s.regs 0 = .inl 0 ∧ OutputsSlice s.mem 0 (productEnc.encode a) ∧
    a.m < 2^w ∧ a.n < 2^w ∧ a.k < 2^w ∧
    a.dest+3+a.m*a.k < 2^w ∧ a.m*a.k*a.n < 2^w

def cost (a : Product) := 4*(a.m*a.k) + a.m*a.k*a.n*20 + 32

theorem compute_writes (h : ready w a s) :
    ∃ t, ExecWithin w program s t a.cost ∧ slice 16 tableEnc w (mul a) t ∧
      Outside s t a.dest (3+a.m*a.k) ∧ Writes w program s a.dest (3+a.m*a.k) := by
  obtain ⟨zero,stored,hm,hn,hk,room,fit⟩ := h
  obtain ⟨first,second⟩ := MatrixAlgorithms.split (l := tableEnc.encode a.toTable)
    (r := tableEnc.encode a.right) stored
  rw [table_length,zero_add] at second
  have left := table_slice.mp first
  have right := table_slice.mp second
  obtain ⟨d,start,ptr,cur,len,ret,header,rest,hw⟩ :=
    setup_spec zero left right hm hn hk room fit
  have endB : a.dest = a.base+a.n*a.k := rfl
  have beginB : a.base = 3+a.m*a.n+3 := rfl
  obtain ⟨t,run,wr,out,_,frame⟩ := product_spec (A := a.A) (B := a.B) ptr cur len
    (fun i => (rest _ (by omega)).trans (left.data i))
    (fun i => (rest _ (by omega)).trans (right.data i))
    hm (by omega) (by omega) hn hk room fit
  have output := header.finish (B := a.A*a.B) ((frame.reg 16 (by decide)).trans ret) room hm hk rest out
    (fun i hi => frame.mem _ (by simp; omega))
  refine ⟨t,(start.within.seq run.within).mono (by unfold cost; omega),
    output.1,output.2,(WritesIn.seq start.within hw wr).mono ?_⟩
  intro i hi
  simp only [Set.mem_union, Set.mem_Ico] at *
  omega

theorem compute (h : ready w a s) :
    ∃ t, ExecWithin w program s t a.cost ∧ slice 16 tableEnc w (mul a) t ∧
      Outside s t a.dest (3+a.m*a.k) := by
  obtain ⟨t,run,out,rest,_⟩ := compute_writes h
  exact ⟨t,run,out,rest⟩

theorem time : Realizes program ready (slice 16 tableEnc) mul cost
    (fun s t => ∃ a, OutputsSlice s.mem 0 (productEnc.encode a) ∧
      Outside s t a.dest (3+a.m*a.k)) := by
  intro w a s h
  obtain ⟨t,run,out,rest⟩ := compute h
  exact ⟨t,run,out,a,h.2.1,rest⟩

def workSize (a : Product) := a.m*a.k*(a.n+1)
def extent (a : Product) := a.dest+a.workSize

theorem init (a : Product) (w : ℕ) (hw : Cslib.WordRAM.logWidth 8 a.extent ≤ w)
    (fit : InputFits w (productEnc.encode a)) : ready w a (initial (productEnc.encode a)) := by
  obtain ⟨hm,hn⟩ := dimensions (a := a.toTable) (w := w)
    (fun _ h => fit.2 _ (List.mem_append_left (tableEnc.encode a.right) h))
  have hk := (dimensions (a := a.right) (w := w)
    (fun _ h => fit.2 _ (List.mem_append_right (tableEnc.encode a.toTable) h))).2
  have room := (space_of_width hw).2
  unfold extent workSize at room
  rw [Nat.mul_add (a.m*a.k), Nat.mul_one] at room
  exact ⟨rfl,initial_slice _,hm,hn,hk,by omega,by omega⟩

theorem mul_work : UniformComputableInO productEnc tableEnc mul workSize (· + 1)
    (fun a w => Cslib.WordRAM.logWidth 8 a.extent ≤ w) := by
  apply time.workAt (c := 33) (by decide) (by decide) init
  intro a
  unfold cost workSize
  rw [Nat.mul_add (a.m*a.k),Nat.mul_one]
  omega

theorem mul_linear : RealComputableInO mul (· + 1) extent := by
  apply time.work (k := 8) (c := 33) (by decide) (by decide) (by decide) init
  intro a
  unfold cost extent workSize
  rw [Nat.mul_add (a.m*a.k),Nat.mul_one]
  omega

end Product
end
end MatrixAlgorithms.Dense
