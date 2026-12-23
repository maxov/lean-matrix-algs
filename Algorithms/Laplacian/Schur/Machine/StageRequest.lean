import Algorithms.Laplacian.Schur.Machine.Request
import Algorithms.Matrix.Core.Copy

/-!
# Preparing the network solve

Read the dimension, construct the preconditioner, slide the original
matrix back three cells, and fill the newly opened gaps with solver
controls. The initial vectors stay in their original locations.
-/
noncomputable section
namespace GraphAlgorithms.Schur.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic

namespace Request
variable {w n : ℕ} {s : D} (u : Request)

private def locate : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.load 14 0)) <|
  .seq (.op (.alu .wordMul 2 ![14,14])) <| .seq (.op (.alu .wordAdd 6 ![14,14])) <|
  .seq (.op (.const 9 (.word 6))) (.op (.alu .wordAdd 6 ![6,9]))

private def slide : Block :=
  .seq (.op (.const 8 (.word 3))) <| .seq (.op (.alu .wordSub 4 ![6,8])) (Kernel.copy 6)

private def literals (a b : ℚ) : Block :=
  .seq (.op (.const 8 (.rational a))) (.op (.const 9 (.rational b)))

private def interval : Block :=
  .seq (.op (.const 9 (.word 2))) <|
    .branch (belowLength 14 9) (literals 1 1) (literals (2/3) (8/3))

private def front : Block :=
  .seq (.op (.alu .wordSub 5 ![4,1])) <| .seq (.op (.load 7 5)) <|
  .seq (Record.emit 5 1 [2]) <| .seq (.op (.alu .wordAdd 5 ![4,2])) interval

private def back : Block :=
  .seq (Record.emit 5 1 [8,0,2]) <|
  .seq (.op (.alu .wordAdd 5 ![5,2])) (Record.emit 5 1 [9,7])

def prepare : Block := .seq locate <| .seq materialize (.seq slide (.seq front back))

def prepTime (n : ℕ) := 224*n^3+7*n^2+48

private theorem unpack (src : OutputsSlice s.mem 0 (enc.encode u)) :
    OutputsSlice s.mem 0 u.vectors ∧ s.mem 0 = .inl u.n ∧
      s.mem (before u.n) = .inr u.ε ∧ Holds s (origin u.n) (Dense.flat u.A) := by
  rw [layout] at src
  obtain ⟨vec,r⟩ := splitCells src
  rw [vectors_length,zero_add,outputsSlice_cons,outputsSlice_cons,outputsSlice_cons,
    outputsSlice_cons,flat_slice] at r
  refine ⟨vec,?_,r.1,r.2.2.2.2⟩
  exact (vector_slice.mp (splitCells vec).1).1

private theorem pack (vec : OutputsSlice s.mem 0 u.vectors)
    (len : s.mem (before u.n) = .inl (u.n*u.n))
    (a : Holds s (matrix u.n) (Dense.flat u.A))
    (ctrl : OutputsSlice s.mem (middle u.n) (controls u.n))
    (c : Holds s (aux u.n) (Dense.flat (Halving.dense u.A)))
    (tol : OutputsSlice s.mem (final u.n) u.criteria) : OutputsSlice s.mem 0 u.prepared := by
  rw [staged]
  apply joinSlices vec
  rw [vectors_length,zero_add,outputsSlice_cons]
  refine ⟨len,joinSlices (flat_slice.mpr a) ?_⟩
  rw [flat_length]
  apply joinSlices ctrl
  rw [show (controls u.n).length = 3 by rfl,(capacity u.n).2.2.2.2.1]
  apply joinSlices (flat_slice.mpr c)
  rw [flat_length]
  exact tol


private theorem locate_spec (zero : s.regs 0 = .inl 0) (dim : s.mem 0 = .inl n)
    (room : reserve n < 2^w) :
    ∃ t, Exec w locate s t 6 ∧ Base n (origin n) t ∧ t.regs 0 = .inl 0 ∧ t.mem = s.mem := by
  obtain ⟨wide,_,base,_,_,size⟩ := capacity n
  have fit := (Nat.le_mul_self n).trans_lt (size.trans room)
  have eq : origin n = n+n+6 := by unfold origin matrix before; omega
  unfold locate
  rw [eq] at wide base ⊢
  refine ⟨_,thenDo 5 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 4 (exec_read (a := 0) (v := .inl n) zero dim (by omega) (decide_eq_true fit)) <|
    thenDo 3 (exec_wordMul (i := n) (j := n) rfl rfl fit fit (size.trans room)) <|
    thenDo 2 (exec_wordAdd (u := n) (v := n) rfl rfl (by omega)) <|
    thenDo 1 (exec_word (by omega : 6 < 2^w))
      (exec_wordAdd (u := n+n) (v := 6) rfl rfl (by omega)),⟨⟨rfl,rfl⟩,rfl,rfl⟩,zero,rfl⟩

private theorem slide_spec (args : Base u.n (origin u.n) s)
    (data : Holds s (origin u.n) (Dense.flat u.A)) (room : reserve u.n < 2^w) :
    ∃ t, Exec w slide s t (7*(u.n*u.n)+5) ∧ Base u.n (origin u.n) t ∧
      t.regs 0 = s.regs 0 ∧ t.regs 4 = .inl (matrix u.n) ∧
      Holds t (matrix u.n) (Dense.flat u.A) ∧ Outside s t (matrix u.n) (u.n*u.n) := by
  obtain ⟨wide,_,base,fit,_,size⟩ := capacity u.n
  unfold final aux at fit
  let d := (s.set 8 (.inl 3)).set 4 (.inl (origin u.n-3))
  have dst : d.regs 4 = .inl (matrix u.n) := rfl
  have h : Base u.n (origin u.n) d := ⟨⟨args.one,args.len⟩,args.src,args.dim⟩
  obtain ⟨t,run,_,out,keep,fr⟩ := Kernel.copy_spec (z := fun i => .inr (Dense.flat u.A i))
    h.toBounds dst h.src (by decide) (size.trans room) (by unfold origin at fit; omega)
    (by omega) (.inr (Nat.le_add_right ..)) data (fun _ => rfl)
  unfold slide
  rw [show 7*(u.n*u.n)+5 = 1+(1+(1+((u.n*u.n)*7+2))) by omega]
  refine ⟨_,(exec_word (by omega : 3 < 2^w)).seq
    ((exec_wordSub (i := origin u.n) (j := 3) (by exact args.src) rfl (base.trans_lt room) (by omega)).seq run),
    ⟨⟨(keep 1 (by decide)).trans h.one,(keep 2 (by decide)).trans h.len⟩,
      (keep 6 (by decide)).trans h.src,(keep 14 (by decide)).trans h.dim⟩,
    keep 0 (by decide),(keep 4 (by decide)).trans dst,out,fr⟩


private def chosen (s : D) (n : ℕ) :=
  ((s.set 9 (.inl 2)).set 8 (.inr (Halving.lower n))).set 9 (.inr (Halving.upper n))

private theorem interval_spec (dim : s.regs 14 = .inl n) (wide : 2 < 2^w) (fit : n < 2^w) :
    ExecWithin w interval s (chosen s n) 5 := by
  have cmp := wordLt_eval (s := s.set 9 (.inl 2)) (idx := 14) (len := 9) fit wide dim rfl
  unfold interval literals chosen Halving.lower Halving.upper
  by_cases small : n < 2
  · simp only [ite_eq_left small]
    exact ((exec_word wide).within.seq
      (.branch_pos (cmp.trans (by simp [small])) ((exec_rational w _).seq
        (exec_rational w _)).within)).mono (by decide)
  simp only [ite_eq_right small]
  exact (exec_word wide).within.seq
    (.branch_neg (cmp.trans (by simp [small])) ((exec_rational w _).seq
      (exec_rational w _)).within)

private theorem head_spec (args : Base u.n (origin u.n) s)
    (dst : s.regs 4 = .inl (matrix u.n)) (tol : s.mem (before u.n) = .inr u.ε)
    (room : reserve u.n < 2^w) :
    ∃ t, ExecWithin w front s t 10 ∧
      Bounds t (u.n*u.n) ∧ t.regs 0 = s.regs 0 ∧ t.regs 5 = .inl (middle u.n) ∧
      t.regs 7 = .inr u.ε ∧ t.regs 8 = .inr (Halving.lower u.n) ∧
      t.regs 9 = .inr (Halving.upper u.n) ∧ t.mem (before u.n) = .inl (u.n*u.n) ∧
      (∀ j, j ≠ before u.n → t.mem j = s.mem j) := by
  obtain ⟨wide,_,base,fit,eq,size⟩ := capacity u.n
  unfold final at fit
  have cap : before u.n + 1 < 2^w := by unfold origin matrix at base; omega
  let d := (s.set 5 (.inl (before u.n))).set 7 (.inr u.ε)
  have sub := exec_wordSub (dst := 5) dst args.one cap (Nat.le_add_left ..)
  obtain ⟨e,write,_,len,saved,f⟩ := Record.emit_spec (s := d)
    (ptr := 5) (one := 1) [2] (p := before u.n) rfl args.one (by decide) (by decide) cap
    (vs := [.inl (u.n*u.n)]) (by exact congrArg (fun a => [a]) args.len)
    (by simp [Record.Valid,admissible,size.trans room])
  have h : Bounds e (u.n*u.n) :=
    ⟨(saved 1 (by decide)).trans args.one,(saved 2 (by decide)).trans args.len⟩
  have add := exec_wordAdd (dst := 5) ((saved 4 (by decide)).trans dst) h.len
    (by omega : middle u.n < 2^w)
  have lit := interval_spec (s := e.set 5 (.inl (middle u.n))) (n := u.n)
    ((saved 14 (by decide)).trans args.dim) (by omega : 2 < 2^w)
    ((Nat.le_mul_self u.n).trans_lt (size.trans room))
  have load := exec_read (s := s.set 5 (.inl (before u.n))) (w := w)
    (addr := 5) (dst := 7) (a := before u.n) (v := .inr u.ε) rfl tol (by omega) rfl
  have run := sub.within.seq (load.within.seq (write.within.seq (add.within.seq lit)))
  refine ⟨_,run,
    ⟨h.one,h.len⟩,saved 0 (by decide),rfl,saved 7 (by decide),rfl,rfl,len.1,?_⟩
  intro j hj
  exact f j (by simp; omega)


private theorem back_spec (args : Bounds s (u.n*u.n)) (zero : s.regs 0 = .inl 0)
    (dst : s.regs 5 = .inl (middle u.n)) (eps : s.regs 7 = .inr u.ε)
    (lo : s.regs 8 = .inr (Halving.lower u.n)) (hi : s.regs 9 = .inr (Halving.upper u.n))
    (room : reserve u.n < 2^w) :
    ∃ t, Exec w back s t 11 ∧ t.regs 0 = .inl 0 ∧
      OutputsSlice t.mem (middle u.n) (controls u.n) ∧
      OutputsSlice t.mem (final u.n) u.criteria ∧
      (∀ j, j < middle u.n ∨ aux u.n ≤ j ∧ j < final u.n → t.mem j = s.mem j) := by
  obtain ⟨_,_,_,fit,eq,size⟩ := capacity u.n
  have le : aux u.n ≤ final u.n := Nat.le_add_right ..
  have regs : [8,0,2].map s.regs = controls u.n := by
    simp only [List.map_cons,List.map_nil,lo,zero,args.len,controls]
  have valid : Record.Valid w (controls u.n) := by
    simp [Record.Valid,admissible,controls,(show 0 < 2^w by omega),size.trans room]
  obtain ⟨d,write,ptr,out,saved,f⟩ := Record.emit_spec [8,0,2] dst args.one
    (by decide) (by decide) (by simp; omega) regs valid
  change d.regs 5 = .inl (middle u.n + 3) at ptr
  rw [eq] at ptr
  have add := exec_wordAdd (dst := 5) ptr ((saved 2 (by decide)).trans args.len)
    (by omega : final u.n < 2^w)
  let e := d.set 5 (.inl (final u.n))
  have top : e.regs 9 = .inr (Halving.upper u.n) := (saved 9 (by decide)).trans hi
  have tol : e.regs 7 = .inr u.ε := (saved 7 (by decide)).trans eps
  have regs' : [9,7].map e.regs = u.criteria := by
    simp only [List.map_cons,List.map_nil,top,tol,criteria]
  have one : e.regs 1 = .inl 1 := (saved 1 (by decide)).trans args.one
  obtain ⟨t,last,_,data,keep,g⟩ := Record.emit_spec [9,7] (ptr := 5) (p := final u.n)
    rfl one (by decide) (by decide) (fit.trans_lt room) regs'
    (by simp [Record.Valid,admissible,criteria])
  refine ⟨_,write.seq (add.seq last),(keep 0 (by decide)).trans ((saved 0 (by decide)).trans zero),
    (out.frame ?_).slice,data.slice,?_⟩
  · intro j _ hj
    change j < middle u.n + 3 at hj
    exact g j (.inl (by omega))
  intro j hj
  exact (g j (.inl (by omega))).trans (f j (by simp; omega))


/-- The setup accepts an arbitrary memory tail and keeps register zero
for the solver setup. Both matrices are ready in their final locations. -/
theorem prepare_spec (zero : s.regs 0 = .inl 0) (src : OutputsSlice s.mem 0 (enc.encode u))
    (room : reserve u.n < 2^w) :
    ∃ t, ExecWithin w prepare s t (prepTime u.n) ∧ t.regs 0 = .inl 0 ∧
      OutputsSlice t.mem 0 u.prepared := by
  obtain ⟨wide,cap,base,_,eq,_⟩ := capacity u.n
  obtain ⟨vec,dim,tol,raw⟩ := unpack u src
  obtain ⟨d,loc,h,z,mem⟩ := locate_spec zero dim room
  obtain ⟨e,build,args,a,c,z',_,f⟩ := materialize_spec u.net h
    (fun i => (congrFun mem _).trans (raw i)) (cap.trans_lt room) (by omega)
  obtain ⟨b,shift,h',z'',dst,mat,g⟩ := slide_spec u args a room
  have early (j) (hj : j < matrix u.n) : b.mem j = s.mem j :=
    (g j (.inl hj)).trans <| (f j (.inl (by unfold tmp origin; omega))).trans (congrFun mem j)
  obtain ⟨r,init,ctrl,id,ptr,eps,lo,hi,len,keep⟩ := head_spec u h' dst
    ((early _ (Nat.lt_succ_self _)).trans tol) room
  obtain ⟨t,last,clear,out,endpoints,safe⟩ := back_spec u ctrl
    (id.trans (z''.trans (z'.trans z))) ptr eps lo hi room
  have run := loc.within.seq (build.seq (shift.within.seq (init.seq last.within)))
  refine ⟨_,run.mono ?_,clear,pack u (MatrixAlgorithms.keepSlice vec ?_) ?_ ?_ out ?_ endpoints⟩
  · unfold prepTime
    rw [pow_two]
    omega
  · intro i lt
    rw [vectors_length] at lt
    unfold middle matrix at safe
    exact (safe _ (.inl (by omega))).trans <| (keep _ (by omega)).trans <| early _ (by unfold matrix; omega)
  · exact (safe _ (.inl (by unfold middle matrix; omega))).trans len
  · intro i
    have lt : matrix u.n + i.val < middle u.n := Nat.add_lt_add_left i.isLt _
    exact (safe _ (.inl lt)).trans <| (keep _ (by unfold matrix; omega)).trans <| mat i
  intro i
  have lt : aux u.n + i.val < final u.n := Nat.add_lt_add_left i.isLt _
  have high : middle u.n ≤ aux u.n + i.val := by omega
  exact (safe _ (.inr ⟨Nat.le_add_right ..,lt⟩)).trans <|
    (keep _ (by unfold middle matrix at high; omega)).trans <|
    (g _ (.inr high)).trans <| c i

end Request
end GraphAlgorithms.Schur.Machine
