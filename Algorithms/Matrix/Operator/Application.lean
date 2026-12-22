import Algorithms.Matrix.Operator.Family

/-! Apply a stored operator to a single vector. The row count, the
length-prefixed vector and the length-prefixed operator are the entire
input. The result starts immediately after them. -/
namespace MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

structure Application (F : Shape) where
  m : ℕ
  n : ℕ
  a : F m n
  x : Vec n

namespace Application
variable {F : Shape} (op : Storage F)

def enc : ValueEncoding real (Application F) :=
  (encProd encWord (encProd vectorEnc cellsEnc)).comap
    (fun z => (z.m,List.ofFn z.x,op.cells z.a)) (by
      rintro ⟨m,n,a,x⟩ ⟨r,c,b,y⟩ eq
      obtain ⟨rfl,hx,ha⟩ := (Prod.mk.inj eq).imp_right Prod.mk.inj
      have hn : n = c := by simpa using congrArg List.length hx
      subst c
      dsimp only at hx ha
      rw [List.ofFn_injective hx,op.inj ha])

def result (op : Family F) (z : Application F) := List.ofFn (op.action z.a z.x)
def base (z : Application F) := 2+z.n+1
def limit (z : Application F) := z.base+(op.cells z.a).length
def extent (z : Application F) := z.limit op+z.m+1

def setup : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.load 14 0)) <| .seq (.op (.load 2 1)) <|
  .seq (.op (.alu .wordAdd 5 ![1,1])) <| .seq (.op (.alu .wordAdd 7 ![5,2])) <|
  .seq (.op (.load 4 7)) <| .seq (.op (.alu .wordAdd 7 ![7,1])) <|
  .seq (.op (.alu .wordAdd 16 ![7,4])) (.op (.alu .wordAdd 4 ![16,1]))

def program (op : Family F) : Block := setup.seq (op.code.seq (.op (.store 16 14)))

variable (z : Application F) {s : D} {w : ℕ}

theorem length : ((enc op).encode z).length = z.limit op := by
  change (.inl z.m :: (vectorEnc.encode (List.ofFn z.x) ++ cellsEnc.encode (op.cells z.a))).length = _
  rw [List.length_cons,List.length_append,vector_length,cells_encode,List.length_cons]
  unfold limit base
  omega

theorem setup_spec (zero : s.regs 0 = .inl 0)
    (stored : OutputsSlice s.mem 0 ((enc op).encode z)) (room : z.extent op < 2^w) :
    ∃ d, Exec w setup s d 9 ∧ Args d z.m z.n z.base 2 (z.limit op+1) ∧
      d.regs 16 = .inl (z.limit op) ∧ Holds d 2 z.x ∧
      OutputsSlice d.mem z.base (op.cells z.a) ∧ d.mem = s.mem := by
  change OutputsSlice s.mem 0 (.inl z.m ::
    (vectorEnc.encode (List.ofFn z.x) ++ cellsEnc.encode (op.cells z.a))) at stored
  obtain ⟨hm,rest⟩ := outputsSlice_cons.mp stored
  obtain ⟨vec,mat⟩ := MatrixAlgorithms.split rest
  rw [vector_length,show 0+1+(z.n+1) = 2+z.n by omega,cells_encode,outputsSlice_cons] at mat
  obtain ⟨hn,data⟩ := vector_slice.mp vec
  have lim : z.limit op = z.base+(op.cells z.a).length := rfl
  have start : z.base = 2+z.n+1 := rfl
  unfold extent at room
  unfold setup
  refine ⟨_,thenDo 8 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 7 (exec_read (a := 0) (v := .inl z.m) (by exact zero) hm (by omega)
      (decide_eq_true (show z.m < 2^w by omega))) <|
    thenDo 6 (exec_read (a := 1) (v := .inl z.n) rfl hn (by omega)
      (decide_eq_true (show z.n < 2^w by omega))) <|
    thenDo 5 (exec_wordAdd (u := 1) (v := 1) rfl rfl (by omega)) <|
    thenDo 4 (exec_wordAdd (u := 2) (v := z.n) rfl rfl (by omega)) <|
    thenDo 3 (exec_read (a := 2+z.n) (v := .inl (op.cells z.a).length) rfl mat.1 (by omega)
      (decide_eq_true (show (op.cells z.a).length < 2^w by omega))) <|
    thenDo 2 (exec_wordAdd (u := 2+z.n) (v := 1) rfl rfl (by omega)) <|
    thenDo 1 (exec_wordAdd (u := z.base) (v := (op.cells z.a).length) rfl rfl (by omega))
      (exec_wordAdd (u := z.limit op) (v := 1) rfl rfl (by omega)),
    ⟨⟨rfl,rfl⟩,zero,rfl,rfl,rfl,rfl⟩,rfl,data,mat.2,rfl⟩

variable (op : Family F) (z : Application F)

theorem run (zero : s.regs 0 = .inl 0)
    (stored : OutputsSlice s.mem 0 ((enc op).encode z)) (room : z.extent op < 2^w) :
    ∃ t, ExecWithin w (program op) s t (op.cost z.a z.x+10) ∧
      slice 16 vectorEnc w (result op z) t ∧ Outside s t (z.limit op) (z.m+1) := by
  obtain ⟨d,start,args,ret,vec,mat,mem⟩ := setup_spec op z zero stored room
  unfold extent at room
  have sp : Space w z.m z.n z.base 2 (z.limit op+1) (op.cells z.a) :=
    ⟨by unfold limit; omega,by unfold limit base; omega,by omega⟩
  obtain ⟨e,exec,_,out,keep,rest⟩ := op.correct z.a args sp mat vec
  have addr := (keep 16 (by decide)).trans ret
  have len := (keep 14 (by decide)).trans args.rows
  have store := Exec.store (x := e) (k := w) (addr := 16) (src := 14) (a := z.limit op)
    (by simp [address,addr,show z.limit op < 2^w by omega])
    (by rw [len]; exact decide_eq_true (show z.m < 2^w by omega))
  rw [len] at store
  refine ⟨_,(start.within.seq (exec.seq store.within)).mono (by omega),
    vector_result (x := op.action z.a z.x) addr (by omega) ?_ ?_,?_⟩
  · simp [Data.write]
  · intro i
    exact (Function.update_of_ne (by omega : z.limit op+1+i.val ≠ z.limit op) _ _).trans (out i)
  · intro i hi
    exact (Function.update_of_ne (by omega : i ≠ z.limit op) _ _).trans
      ((rest _ (by omega)).trans (congrFun mem i))

def ready : Rep real 24 (Application F) := fun w a s => entry (enc op) w a s ∧ a.extent op < 2^w

theorem time : Realizes (program op) (ready op) (slice 16 vectorEnc) (result op)
    (fun a => op.cost a.a a.x+10)
    (fun s t => ∃ a : Application F, OutputsSlice s.mem 0 ((enc op).encode a) ∧ Outside s t (a.limit op) (a.m+1)) := by
  rintro w a _ ⟨⟨_,_,rfl⟩,room⟩
  obtain ⟨t,exec,out,rest⟩ := run op a rfl (initial_slice _) room
  exact ⟨t,exec,out,a,initial_slice _,rest⟩

theorem work {size : Application F → ℕ} {c : ℕ}
    (pc : (program op).size < 2^8) (pos : 0 < c)
    (cost : ∀ a, op.cost a.a a.x+11 ≤ c*(size a+1)) :
    UniformComputableInO (enc op) vectorEnc (result op) size (· + 1)
      (fun a w => Cslib.WordRAM.logWidth 8 (a.extent op) ≤ w) := by
  apply (time op).workAt pc pos _ cost
  intro a w hw fit
  obtain ⟨wide,room⟩ := space_of_width hw
  exact ⟨⟨wide,fit,rfl⟩,by omega⟩

end Application
end
end MatrixAlgorithms.Operator
