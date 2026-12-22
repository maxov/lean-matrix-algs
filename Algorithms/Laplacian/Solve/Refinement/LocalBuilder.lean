import Algorithms.Laplacian.Solve.Refinement.LocalHeader

namespace GraphAlgorithms.Refinement
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open MatrixAlgorithms.SparseFactor MatrixAlgorithms.Preconditioned
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {w n m p q u : ℕ} {s t : D}

variable (a : Problem)

abbrev pivotBase := cache a+5

def startLocal : Block := .seq (LapMatrix.locate false) <|
  .seq (.op (.alu .wordAdd 4 ![4,1])) <| .seq header <| .seq (.op (.copy 18 12)) <|
  .seq (.op (.copy 12 6)) (.op (.copy 13 4))

theorem startLocal_spec (zero : s.regs 0 = .inl 0)
    (sys : OutputsSlice s.mem 0 (enc.encode a)) (fit : pivotBase a+a.n < 2^w) :
    ∃ t, Exec w startLocal s t 30 ∧
      Edges.Table a.G a.G.weight w 1 (COO.columns a.m) (COO.weights a.m)
        (COO.weights a.m) (pivotBase a) t ∧
      Header t a.n ∧ t.regs 18 = .inl (COO.width a.m) ∧ t.regs 13 = .inl (pivotBase a) ∧
      OutputsSlice t.mem (cache a) (words a.n) ∧ Outside s t (cache a) 5 := by
  have off : pivotBase a = number a+1+5 := rfl
  have pos := LapMatrix.positions false a.n a.m
  have bounds : 1+a.m ≤ number a ∧ COO.columns a.m+a.m ≤ number a ∧
      COO.weights a.m+a.m ≤ number a ∧ COO.width a.m+a.n ≤ number a := pos
  obtain ⟨d,loc,tab,dim,_,mem⟩ := LapMatrix.locate_spec false zero (unpack a sys).1
    (by omega : number a < 2^w)
  have move := exec_wordAdd (dst := 4) (u := number a) tab.ptr.dest tab.ptr.one
    (by unfold cache; omega : cache a < 2^w)
  let e := d.set 4 (.inl (cache a))
  have z := (Elimination.keeps loc 0 (by decide)).trans zero
  have h : Header e a.n := ⟨z,tab.ptr.one,dim⟩
  obtain ⟨u,run,dst,head,rest⟩ := header_spec h (p := cache a) rfl fit
  have x := (Elimination.keeps run 12 (by decide)).trans tab.ptr.vec
  have v := (Elimination.keeps run 6 (by decide)).trans tab.ptr.weights
  have copyX := exec_copy (dst := 18) x (by omega : COO.width a.m < 2^w)
  have copyV := exec_copy (s := u.set 18 (.inl (COO.width a.m))) (a := 6) (dst := 12)
    (n := COO.weights a.m) v (by omega : COO.weights a.m < 2^w)
  have cursor := exec_copy (s := (u.set 18 (.inl (COO.width a.m))).set 12 (.inl (COO.weights a.m)))
    (a := 4) (dst := 13) (n := pivotBase a) dst (by omega : pivotBase a < 2^w)
  have edges := tab.edges.keep rest (by unfold cache; omega) (by unfold cache; omega)
    (by unfold cache; omega)
  have one := (Elimination.keeps run 1 (by decide)).trans tab.ptr.one
  refine ⟨_,loc.seq (move.seq (run.seq (copyX.seq (copyV.seq cursor)))),
    ⟨⟨⟨one,(Elimination.keeps run 2 (by decide)).trans tab.ptr.len⟩,
      (Elimination.keeps run 7 (by decide)).trans tab.ptr.rows,
      (Elimination.keeps run 5 (by decide)).trans tab.ptr.cols,v,rfl,dst⟩,
      ⟨edges.row,edges.col,edges.weight⟩,edges.weight,by omega,by omega,by omega,by omega,by omega⟩,
    ⟨(Elimination.keeps run 0 (by decide)).trans z,one,(Elimination.keeps run 14 (by decide)).trans dim⟩,
    rfl,rfl,head,fun i hi => (rest i hi).trans (congrFun mem _)⟩

def adjust : Block := .seq (.op (.copy 5 4)) <| .seq (.op (.copy 2 14)) (update (.seq (pair 18) pivotSum))
def buildLocal : Block := .seq startLocal (.seq Edges.degreeBody adjust)
def localTime (n m : ℕ) := 15*n+22*m+45

theorem local_spec (zero : s.regs 0 = .inl 0) (sys : OutputsSlice s.mem 0 (enc.encode a))
    (fit : pivotBase a+a.n < 2^w) :
    ∃ t, ExecWithin w buildLocal s t (localTime a.n a.m) ∧ t.regs 0 = .inl 0 ∧
      OutputsSlice t.mem 0 (enc.encode a) ∧ OutputsSlice t.mem (cache a) (packed a (localData a)) ∧
      Outside s t (cache a) (a.n+5) := by
  obtain ⟨d,init,tab,h,x,cur,head,mem⟩ := startLocal_spec a zero sys fit
  obtain ⟨e,run,_,degree,frame⟩ := Edges.degree_spec tab cur h.rows fit
  have keep (i : Reg) (safe : Edges.degreeBody.ops.all (fun o => decide (Frame.destination o ≠ some i))) :
      e.regs i = d.regs i :=
    Frame.reg_of_untouched run i fun o ho => of_decide_eq_true (List.all_eq_true.mp safe o ho)
  have ptr := (keep 4 (by decide)).trans tab.ptr.dest
  have pass := exec_copy (dst := 5) ptr (by omega : pivotBase a < 2^w)
  have count := exec_copy (s := e.set 5 (.inl (pivotBase a))) (dst := 2) (a := 14) (n := a.n)
    ((keep 14 (by decide)).trans h.rows) (by omega : a.n < 2^w)
  let u := (e.set 5 (.inl (pivotBase a))).set 2 (.inl a.n)
  have before : COO.width a.m+a.n ≤ number a := (LapMatrix.positions false a.n a.m).2.2.2
  have off : pivotBase a = cache a+5 := rfl
  have base : cache a = number a+1 := rfl
  have data := (LapMatrix.unpack (unpack a sys).1).2.2.2
  have diag : Holds u (COO.width a.m) a.x :=
    fun i => (frame _ (by omega)).trans ((mem _ (by omega)).trans (data i))
  obtain ⟨t,update,_,out,regs,rest⟩ := zip_spec (s := u) (lhs := 18) (p := COO.width a.m) (out := pivotBase a) (x := a.x) (n := a.n) (y := a.G.degree) (q := pivotBase a)
    pivotSum_spec ⟨(keep 1 (by decide)).trans h.one,rfl⟩ ((keep 18 (by decide)).trans x) rfl ptr
    (by decide) fit.le (by omega) (by omega) fit.le (by omega) (.inr le_rfl) diag degree
  have outside : Outside s t (cache a) (a.n+5) :=
    fun i hi => (rest _ (by omega)).trans ((frame _ (by omega)).trans (mem _ (by omega)))
  refine ⟨_,(init.within.seq (run.seq (pass.seq (count.seq update)).within)).mono ?_,
    (regs 0 (by decide)).trans ((keep 0 (by decide)).trans h.zero),
    keepSlice sys ?_,output_local a (keepSlice head ?_) out,outside⟩
  · unfold localTime; omega
  · intro i hi
    rw [size] at hi
    exact outside _ (by omega)
  · intro i hi
    change i < 5 at hi
    exact (rest _ (by omega)).trans (frame _ (by omega))

end
end GraphAlgorithms.Refinement
