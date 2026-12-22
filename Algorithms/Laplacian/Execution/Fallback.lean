import Algorithms.Laplacian.Factor.Common.Output
import Algorithms.Machine.Randomness.Online.Space

/-! A separate bounded RAM routine for timeout. Its input is the
dimension and four zero words. Returning register 0 gives an empty edit
list with zero pivots. Returning register 4 gives the zero vector. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact.Fallback
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online MatrixAlgorithms.SparseFactor MatrixAlgorithms.Operator
noncomputable section
variable {n w : ℕ}

def blank (n : ℕ) : Raw n n := ⟨rfl,[],0⟩

def start (n : ℕ) := MatrixAlgorithms.initial [.inl 0,.inl 0,.inl 0,.inl 0,.inl n]

def header : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.const 4 (.word 4))) <|
  .seq (.op (.load 2 4)) <| .seq (.op (.alu .wordAdd 3 ![2,4])) <|
  .seq (.op (.store 0 3)) <| .seq (.op (.const 5 (.word 5))) (.op (.const 8 (.rational 0)))

def program : Block := .seq header (alloc 5 2 6 1 8)
def time (n : ℕ) := 7+(4*n+3)+1

structure Ready (n w : ℕ) (y : D) : Prop where
  run : Exec w program (start n) y (7+(4*n+3))
  factor : slice 0 resultEnc w ⟨n,blank n⟩ y
  vector : slice 4 vectorEnc w (List.ofFn (0 : Vec n)) y

theorem build (fit : 5+n < 2^w) : ∃ y, Ready n w y := by
  have data := initial_slice [.inl 0,.inl 0,.inl 0,.inl 0,.inl n]
  change OutputsSlice (start n).mem 0 _ at data
  simp only [outputsSlice_cons] at data
  let s := ((((start n).set 1 (.inl 1)).set 4 (.inl 4)).set 2 (.inl n)).set 3 (.inl (n+4))
  let x := ((s.write 0 (.inl (n+4))).set 5 (.inl 5)).set 8 (.inr 0)
  have run : Exec w header (start n) x 7 :=
    thenDo 6 (exec_word (by omega)) <| thenDo 5 (exec_word (by omega)) <|
    thenDo 4 (exec_read (a := 4) (v := .inl n) rfl (by exact data.2.2.2.2.1)
      (by omega) (decide_eq_true (by omega : n < 2^w))) <|
    thenDo 3 (exec_wordAdd (u := n) (v := 4) rfl rfl (by omega)) <|
    thenDo 2 (Exec.store (M := real) (a := 0)
      (by change address (K := ℝ) w (.inl 0) = _; simp [address])
      (by exact decide_eq_true (by omega : n+4 < 2^w))) <|
    thenDo 1 (exec_word (by omega)) exec_zero
  obtain ⟨y,fill,_,_,_,arr,fr⟩ := alloc_spec (s := x) (ptr := 5) (len := 2)
    (limit := 6) (one := 1) (value := 8) (v := .inr 0)
    rfl rfl rfl rfl fit rfl (by decide) (by decide) (by decide)
  have vec : OutputsSlice y.mem 4 (vectorEnc.encode (List.ofFn (0 : Vec n))) := by
    rw [vector_slice]
    exact ⟨(fr.mem 4 (by simp)).trans (by exact data.2.2.2.2.1),fun i => arr _ i.isLt⟩
  have fac : OutputsSlice y.mem 0 (cellsEnc.encode (cells (blank n).ops (blank n).pivot)) := by
    rw [cells_encode,cells_length]
    simp only [blank,List.length_nil,mul_zero,zero_add]
    change OutputsSlice y.mem 0 (.inl (n+4) :: .inl 0 :: .inl 0 :: .inl 0 ::
      vectorEnc.encode (List.ofFn (0 : Vec n)))
    rw [outputsSlice_cons,outputsSlice_cons,outputsSlice_cons,outputsSlice_cons]
    exact ⟨(fr.mem 0 (by simp)).trans (by simp [x,Data.set,Data.write]),
      (fr.mem 1 (by simp)).trans (by exact data.2.1),
      (fr.mem 2 (by simp)).trans (by exact data.2.2.1),
      (fr.mem 3 (by simp)).trans (by exact data.2.2.2.1),vec⟩
  refine ⟨y,run.seq fill,?_,4,fr.reg 4 (by decide),by omega,?_,vec,?_⟩
  · obtain ⟨ptr,addr,small,room,mem,valid⟩ :=
      result_slice (F := blank n) (w := w) (t := y.set 7 (.inl 0)) (p := 0)
        rfl fac (by simp [blank]; omega)
    change (Sum.inl 0 : ℕ ⊕ ℝ) = .inl ptr at addr
    cases addr
    exact ⟨0,fr.reg 0 (by decide),small,room,mem,valid⟩
  · rw [vector_length]; omega
  rw [vector_cells]
  intro a ha
  simp only [List.mem_cons,List.mem_ofFn] at ha
  rcases ha with rfl | ⟨i,rfl⟩
  · exact decide_eq_true (by omega : n < 2^w)
  rfl

variable {src : Online.Source}

/-- Run a deterministic block within the randomized instruction set.
A failed or unfinished fallback would return register zero of its last
state. The path theorem excludes that case for this program. -/
def drive (src : Online.Source) (p : Flat.Program 24) : ℕ → Flat.State 24 → Flat.Exit 24
  | 0, x => (x.2.regs 0,x.2)
  | t+1, x =>
    match Flat.step src p x with
    | .next y => drive src p t y
    | .halt a => a
    | _ => (x.2.regs 0,x.2)

theorem drive_path {x y : Flat.State 24} {p : Flat.Program 24} {t : ℕ}
    {a : Flat.Exit 24} (path : Flat.Path src p x y t)
    (last : Flat.step src p y = .halt a) : drive src p (t+1) x = a := by
  induction path using Relation.RelatesInSteps.head_induction_on with
  | hrefl => rw [drive,last]
  | hhead h _ ih => rw [drive,h]; exact ih

def out (src : Online.Source) (n : ℕ) (reg : Reg) :=
  drive src ((Flat.Block.cpu program).program reg) (time n) (0,start n)

theorem correct {y : D} {reg : Reg} {β : Type} {enc : ValueEncoding real β} {val : β}
    (h : Ready n src.width y) (fit : program.size < 2^src.width)
    (ret : slice reg enc src.width val y) :
    Returns src.width (out src n reg) (enc.encode val) ∧
      Executes src.width (program.program reg) ⟨0,start n⟩ (out src n reg).1 (time n) := by
  obtain ⟨valid,read⟩ := returned (src := src) ret
  have place := Flat.Placed.top (s := src) (.cpu program) reg fit
  have path := place.cpu h.run
  rw [zero_add] at path
  have e : out src n reg = (y.regs reg,y) :=
    drive_path path ((Flat.Block.cpu program).halt reg fit valid)
  rw [e]
  exact ⟨read,h.run.executes _ (fun i hi => decide_eq_true (hi.trans_lt fit)) valid⟩

structure Fits (s : Online.Source) (n : ℕ) : Prop where
  memory : 5+n < 2^s.width
  code : program.size < 2^s.width

theorem factor (h : Fits src n) :
    Returns src.width (out src n 0) (resultEnc.encode ⟨n,blank n⟩) := by
  obtain ⟨_,ok⟩ := build h.memory
  exact (correct (src := src) ok h.code ok.factor).1

theorem vector (h : Fits src n) :
    Returns src.width (out src n 4) (vectorEnc.encode (List.ofFn (0 : Vec n))) := by
  obtain ⟨_,ok⟩ := build h.memory
  exact (correct (src := src) ok h.code ok.vector).1

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact.Fallback
