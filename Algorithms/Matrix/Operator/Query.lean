import Algorithms.Matrix.Operator.Application
import Algorithms.Matrix.Operator.Plan

/-!
# Standalone application of a composed operator

The last input word gives the temporary vector capacity computed from the
plan's shapes. This word is consumed before the result length replaces it.
No temporary cell starts with a prescribed value.
-/
namespace MatrixAlgorithms.Operator.Plan
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section
variable {F : Shape} (A : Plan F) (z : Application F) {w : ℕ}

def encoding : ValueEncoding real (Application F) :=
  (encProd (Application.enc A) encWord).comap (fun z => (z,A.temp z.a))
    (fun _ _ eq => (Prod.mk.inj eq).1)

def result := List.ofFn (A.action z.a z.x)
def stack := z.limit A + 1 + z.m + A.temp z.a
def extent := stack A z + A.depth

def position : Block :=
  .seq (.op (.load 23 16)) <| .seq (.op (.alu .wordAdd 23 ![4,23]))
    (.op (.alu .wordAdd 23 ![23,14]))

def program : Block :=
  .seq Application.setup <| .seq position (.seq A.code (.op (.store 16 14)))

theorem query {s : D} (zero : s.regs 0 = .inl 0)
    (data : OutputsSlice s.mem 0 ((encoding A).encode z)) (room : extent A z < 2^w) :
    ∃ t, ExecWithin w (program A) s t (A.cost z.a z.x+13) ∧
      slice 16 vectorEnc w (result A z) t ∧
      ∀ j, j < z.limit A ∨ extent A z ≤ j → t.mem j = s.mem j := by
  change OutputsSlice s.mem 0 ((Application.enc A).encode z ++ [.inl (A.temp z.a)]) at data
  obtain ⟨head,tail⟩ := MatrixAlgorithms.split data
  rw [zero_add,Application.length,outputsSlice_cons] at tail
  have limit : z.limit A = z.base+(A.cells z.a).length := rfl
  have base : z.base = 2+z.n+1 := rfl
  have st : stack A z = z.limit A+1+z.m+A.temp z.a := rfl
  have bound : extent A z = stack A z + A.depth := rfl
  obtain ⟨d,start,h,ptr,vec,mat,mem⟩ := Application.setup_spec A z zero head
    (by unfold Application.extent; omega : z.extent A < 2^w)
  let e := ((d.set 23 (.inl (A.temp z.a))).set 23 (.inl (z.limit A+1+A.temp z.a))).set 23
    (.inl (z.limit A+1+A.temp z.a+z.m))
  have off : Exec w position d e 3 := by
    unfold position
    exact thenDo 2 (exec_read ptr ((congrFun mem _).trans tail.1) (by omega)
        (decide_eq_true (show A.temp z.a < 2^w by omega))) <|
      thenDo 1 (exec_wordAdd (u := z.limit A+1) (v := A.temp z.a) h.dest rfl (by omega))
        (exec_wordAdd (u := z.limit A+1+A.temp z.a) (v := z.m) rfl h.rows (by omega))
  have args : Args e z.m z.n z.base 2 (z.limit A+1) :=
    ⟨⟨h.one,h.len⟩,h.zero,h.rows,h.matrix,h.source,h.dest⟩
  have sp : e.regs 23 = .inl (stack A z) := by rw [st,Nat.add_right_comm]; rfl
  have space : Room w z.m z.n z.base 2 (z.limit A+1) (stack A z) (stack A z) (extent A z)
      (A.temp z.a) A.depth (A.cells z.a) :=
    ⟨⟨by omega,by omega,by omega⟩,le_rfl,le_rfl,le_rfl,room⟩
  obtain ⟨t,run,out,save,rest⟩ := A.correct z.a (x := z.x) args sp space mat vec
  have ret : t.regs 16 = .inl (z.limit A) := (save 16 (by decide)).trans ptr
  have len := (save 14 (by decide)).trans args.rows
  have put := Exec.store (x := t) (k := w) (addr := 16) (src := 14) (a := z.limit A)
    (by simp [address,ret,show z.limit A < 2^w by omega])
    (by rw [len]; exact decide_eq_true (show z.m < 2^w by omega))
  rw [len] at put
  refine ⟨_,(start.within.seq (off.within.seq (run.seq put.within))).mono (by omega),
    vector_result (x := A.action z.a z.x) ret (by omega) ?_ ?_,?_⟩
  · simp [Data.write]
  · intro i
    exact (Function.update_of_ne (by omega : z.limit A+1+i.val ≠ z.limit A) _ _).trans (out i)
  · intro j hj
    exact (Function.update_of_ne (by omega : j ≠ z.limit A) _ _).trans
      ((rest j (by omega)).trans (congrFun mem j))

def width := Cslib.WordRAM.logWidth 8 (extent A z + (program A).size)

/-- Single encoded query through halt. Width covers the program, the input
and all scratch. The call proof reads each needed cell directly. -/
theorem query_run (wide : A.width z ≤ w) :
    ∃ t, ExecutesSlice (M := real) w ((program A).program 16)
      (.initList (.inl 0) ((encoding A).encode z)) (vectorEnc.encode (result A z)) t ∧
      t ≤ A.cost z.a z.x + 14 := by
  have hw := (space_of_width wide).2
  obtain ⟨_,⟨_,time,exec⟩,out,_⟩ := query A z (w := w) (s := initial ((encoding A).encode z))
    rfl (initial_slice _) (by omega)
  exact ⟨_,out.halt exec (by omega),by omega⟩

theorem uniform :
    UniformComputableInTime (encoding A) vectorEnc (result A) (fun z _ => A.cost z.a z.x+14)
      (fun z w => width A z ≤ w) := by
  exact ⟨24,(program A).program 16,fun x _ =>
    ⟨InputFits.exists_ge _ _,result A x,rfl,fun _ wide _ => A.query_run x wide⟩⟩

theorem work {size : Application F → ℕ} {c : ℕ} (pos : 0 < c)
    (price : ∀ z, A.cost z.a z.x + 14 ≤ c*(size z+1)) :
    UniformComputableInO (encoding A) vectorEnc (result A) size (· + 1)
      (fun z w => width A z ≤ w) :=
  ⟨_,uniform A,c,0,pos,fun x _ _ _ _ _ => price x⟩

alias query_call := query
alias query_work := work

end
end MatrixAlgorithms.Operator.Plan
