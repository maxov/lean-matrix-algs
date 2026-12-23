import Algorithms.Laplacian.Solve.Refinement.Input

namespace GraphAlgorithms.Refinement
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open MatrixAlgorithms.SparseFactor MatrixAlgorithms.Preconditioned
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {w n m p q u : ℕ} {s t : D}

variable (a : Problem) (f : Raw a.n a.n)

def resultPtr := cache a+(packed a f).length

def room (w : ℕ) : Prop :=
  resultPtr a f+1+a.n+a.n+a.n < 2^w ∧ 4*a.bits < 2^w

def locate : Block :=
  .seq (LapMatrix.locate false) <| .seq (.op (.load 16 4)) <|
  .seq (.op (.alu .wordAdd 16 ![16,16])) <| .seq (.op (.alu .wordAdd 16 ![16,16])) <|
  .seq (.op (.copy 20 15)) <| .seq (.op (.copy 18 0)) <|
  .seq (.op (.alu .wordAdd 19 ![4,1])) <| .seq (.op (.load 21 19)) <|
  .seq (.op (.alu .wordAdd 19 ![19,1])) (.op (.alu .wordAdd 21 ![19,21]))

theorem locate_spec (zero : s.regs 0 = .inl 0) (sys : OutputsSlice s.mem 0 (enc.encode a))
    (stored : OutputsSlice s.mem (cache a) (packed a f)) (fit : room a f w) :
    ∃ t, Exec w locate s t 23 ∧
      Prepared Edges.shiftedLap family (task a f) w 0 (cache a+1) (LapMatrix.rhs false a.n a.m)
        (resultPtr a f) t ∧ t.mem = s.mem := by
  obtain ⟨mat,vec,prec⟩ := unpack a sys
  obtain ⟨space,count⟩ := fit
  let len := (cells f.ops f.pivot).length
  have eq : resultPtr a f = cache a+1+len := by
    rw [resultPtr,packed,cells_encode,List.length_cons]
    unfold len; omega
  have atEnd : number a = LapMatrix.rhs false a.n a.m+a.n := rfl
  have off : cache a = number a+1 := rfl
  obtain ⟨d,init,tab,n,src,mem⟩ := LapMatrix.locate_spec false zero mat (by omega : number a < 2^w)
  have z := (Frame.saved init.within 0 (by decide)).trans zero
  rw [packed,cells_encode,outputsSlice_cons] at stored
  have ha : 0+(Edges.shiftedLap.cells (task a f).a).length ≤ resultPtr a f := by
    change 0+(LapMatrix.enc.encode a.toRequest).length ≤ _
    rw [LapMatrix.length]
    have := (LapMatrix.positions false a.n a.m).2.2.2
    change LapMatrix.stop a.n a.m ≤ number a at this
    omega
  have hb : cache a+1+(family.cells (task a f).d).length ≤ resultPtr a f := eq.ge
  have bits : d.mem (number a) = .inl a.bits := (congrFun mem _).trans prec
  have length : d.mem (cache a) = .inl len := (congrFun mem _).trans stored.1
  unfold locate
  refine ⟨_,thenDo 9 init <|
    thenDo 8 (exec_read tab.ptr.dest bits (by omega : number a < 2^w) (decide_eq_true (by omega : a.bits < 2^w))) <|
    thenDo 7 (exec_wordAdd (u := a.bits) (v := a.bits) rfl rfl (by omega)) <|
    thenDo 6 (exec_wordAdd (u := a.bits+a.bits) (v := a.bits+a.bits) rfl rfl (by omega)) <|
    thenDo 5 (exec_copy (n := LapMatrix.rhs false a.n a.m) (by exact src) (by omega)) <|
    thenDo 4 (exec_copy (n := 0) (by exact z) (by omega)) <|
    thenDo 3 (exec_wordAdd (u := number a) (v := 1) (by exact tab.ptr.dest) (by exact tab.ptr.one)
      (by omega)) <|
    thenDo 2 (exec_read (a := cache a) rfl length (by omega)
      (decide_eq_true (by omega : len < 2^w))) <|
    thenDo 1 (exec_wordAdd (u := cache a) (v := 1) rfl (by exact tab.ptr.one) (by omega))
      (exec_wordAdd (u := cache a+1) (v := len) rfl rfl (by omega)),
    ⟨⟨z,tab.ptr.one,n⟩,?_,rfl,rfl,rfl,?_,
      fun i => (congrFun mem _).trans (vec i),fun i hi => (congrFun mem _).trans (mat i hi),
      fun i hi => (congrFun mem _).trans (stored.2 i hi),ha,hb,
      (show LapMatrix.rhs false a.n a.m+a.n ≤ resultPtr a f by omega),space,count⟩,mem⟩
  · change _ = Sum.inl (4*a.bits)
    rw [show 4*a.bits = a.bits+a.bits+(a.bits+a.bits) by omega]
    rfl
  · rw [eq]; rfl

def query : Block := .seq locate (fromZero Edges.shiftedLap family)
def cost (n m z bits : ℕ) := 4*n+38+4*bits*stepCost n m z

theorem query_spec (zero : s.regs 0 = .inl 0) (sys : OutputsSlice s.mem 0 (enc.encode a))
    (stored : OutputsSlice s.mem (cache a) (packed a f)) (fit : room a f w) :
    ∃ t, ExecWithin w query s t (cost a.n a.m f.ops.length a.bits) ∧
      slice 17 vectorEnc w (List.ofFn (answer a f)) t ∧
      OutputsSlice t.mem 0 (enc.encode a) ∧ OutputsSlice t.mem (cache a) (packed a f) ∧
      Outside s t (resultPtr a f) (1+a.n+a.n+a.n) ∧ t.regs 17 = .inl (resultPtr a f) := by
  obtain ⟨d,init,h,mem⟩ := locate_spec a f zero sys stored fit
  obtain ⟨t,run,ptr,out,len,rest⟩ := fromZero_spec h rfl rfl
  have frame : Outside s t (resultPtr a f) (1+a.n+a.n+a.n) :=
    fun j hj => (rest j hj).trans (congrFun mem _)
  have ok := fit.1
  have eq : (task a f).n = a.n := rfl
  refine ⟨_,(init.within.seq run).mono ?_,vector_result (x := answer a f) ptr (by omega) len out,
    keepSlice sys ?_,keepSlice stored ?_,frame,ptr⟩
  · unfold cost
    have := loop_bound a f
    omega
  · intro i hi
    rw [size] at hi
    exact frame _ (Or.inl (by unfold resultPtr; omega))
  · exact fun i hi => frame _ (.inl (by unfold resultPtr; omega))

theorem query_factor (F : Factor a.n) (zero : s.regs 0 = .inl 0)
    (sys : OutputsSlice s.mem 0 (enc.encode a))
    (stored : OutputsSlice s.mem (cache a) (packed a F.raw)) (fit : room a F.raw w) :
    ∃ t, ExecWithin w query s t (cost a.n a.m F.ops.length a.bits) ∧
      slice 17 vectorEnc w (List.ofFn (SparseFactor.iterate F a.A a.b (4*a.bits))) t ∧
      OutputsSlice t.mem 0 (enc.encode a) ∧ OutputsSlice t.mem (cache a) (packed a F.raw) := by
  obtain ⟨_,run,out,sys',stored',_⟩ := query_spec a F.raw zero sys stored fit
  rw [answer_eq] at out
  exact ⟨_,run,out,sys',stored'⟩

end
end GraphAlgorithms.Refinement
