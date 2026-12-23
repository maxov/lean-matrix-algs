import Algorithms.Matrix.Elimination.SolveWork

namespace MatrixAlgorithms.Elimination
open MatrixAlgorithms.Dense Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {n w q p : ℕ} {s d t : D} {A X : Mat n n} {v : Vec n} {k : Fin n}

/-- Two successive solves sharing one inverse. Both results are returned contiguously. -/
structure Two (K : Type := ℝ) extends RHS K where
  c : Fin n → K

def twoEnc (K : Type := ℝ) [Field K] [LinearOrder K] : ValueEncoding (ordered K) (Two K) :=
  (encProd (rhsEnc K) (encList encField)).comap (fun a => (a.toRHS,List.ofFn a.c)) (by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    obtain ⟨rfl,e⟩ := Prod.mk.inj h
    exact congrArg (Two.mk a) (List.ofFn_injective e))

abbrev resultEnc := encProd vectorEnc vectorEnc

def solutions {K : Type} [Field K] [DecidableEq K] (a : Two K) :=
  (solution a.toRHS,List.ofFn (a.A⁻¹ *ᵥ a.c))

abbrev pairBase (n : ℕ) := base n+1+n
abbrev stride (n : ℕ) := n*n+1+n

def pairSetup : Block :=
  .seq solveSetup <| .seq (.op (.alu .wordAdd 22 ![6,1])) <|
  .seq (.op (.alu .wordAdd 6 ![22,14])) <| .seq (.op (.alu .wordAdd 20 ![2,1]))
    (.op (.alu .wordAdd 20 ![20,14]))

def pairProgram : Block := .seq pairSetup <| .seq solve <|
  .seq (.op (.copy 23 16)) <| .seq (.op (.copy 15 22)) (queryAt 20)

def pairTime (n : ℕ) := solveTime n+queryTime n+15

def pairReady : Rep real 24 Two := fun w a s => s.regs 0 = .inl 0 ∧
  OutputsSlice s.mem 0 (twoEnc.encode a) ∧ pairBase a.n+scratch a.n+2+a.n < 2^w

variable {a : Two}

structure PairData (a : Two) (s : D) : Prop extends Input a.n 3 (pairBase a.n) s where
  x : s.regs 15 = .inl (lastCell a.n+1)
  y : s.regs 22 = .inl (base a.n+1)
  offset : s.regs 20 = .inl (stride a.n)
  data : Holds s 3 (flat a.A)
  lhs : Holds s (lastCell a.n+1) a.b
  rhs : Holds s (base a.n+1) a.c

theorem pairSetup_spec (h : pairReady w a s) :
    ∃ d, Exec w pairSetup s d 13 ∧ PairData a d ∧ d.mem = s.mem := by
  obtain ⟨zero,data,room⟩ := h
  obtain ⟨first,second⟩ := MatrixAlgorithms.split (l := rhsEnc.encode a.toRHS)
    (r := vectorEnc.encode (List.ofFn a.c)) data
  have len : (rhsEnc.encode a.toRHS).length = base a.n := by
    change (tableEnc.encode a.toSquare.table ++ vectorEnc.encode (List.ofFn a.b)).length = _
    rw [List.length_append,table_length,vector_length]
    change 3+a.n*a.n+(a.n+1) = _
    unfold base lastCell
    omega
  rw [len,zero_add] at second
  have rhs := (vector_slice.mp second).2
  have endB : pairBase a.n = base a.n+1+a.n := rfl
  unfold scratch at room
  have init : solveReady w a.toRHS s := ⟨zero,first,by
    unfold scratch
    omega⟩
  obtain ⟨d,run,g,ptr,input,lhs,mem⟩ := solveSetup_spec init
  unfold pairSetup
  refine ⟨_,thenDo 4 run <| thenDo 3 (exec_wordAdd g.inv g.one (by omega)) <|
    thenDo 2 (exec_wordAdd (u := base a.n+1) (v := a.n) rfl (by exact g.dim) (by omega)) <|
    thenDo 1 (exec_wordAdd (u := a.n*a.n) (v := 1) (by exact g.len) (by exact g.one) (by omega))
      (exec_wordAdd (u := a.n*a.n+1) (v := a.n) rfl (by exact g.dim) (by omega)),
    ⟨⟨⟨g.one,g.len⟩,g.mat,rfl,g.dim⟩,ptr,rfl,rfl,
      fun i => (congrFun mem _).trans (input i),fun i => (congrFun mem _).trans (lhs i),
      fun i => (congrFun mem _).trans (rhs i)⟩,mem⟩

private theorem both {x y : Vec n} {p q : ℕ} (left : Solution x p s)
    (right : Solution y q t) (ptr : t.regs 23 = .inl p) (offset : p+1+n = q)
    (rest : Outside s t q (1+n)) (room : q+1+n < 2^w) :
    slice 23 resultEnc w (List.ofFn x,List.ofFn y) t := by
  have a := left.answer (by omega : p+1+n < 2^w)
  have b := right.answer room
  obtain ⟨u,_,_,_,_,va⟩ := a
  obtain ⟨v,_,_,_,_,vb⟩ := b
  change ∃ k, t.regs 23 = .inl k ∧ k < 2^w ∧
    k+(vectorEnc.encode (List.ofFn x) ++ vectorEnc.encode (List.ofFn y)).length ≤ 2^w ∧
    OutputsSlice t.mem k (vectorEnc.encode (List.ofFn x) ++ vectorEnc.encode (List.ofFn y)) ∧ _
  refine ⟨p,ptr,by omega,by rw [List.length_append,vector_length,vector_length]; omega,
    joinSlices (vector_slice.mpr ⟨(rest _ (by omega)).trans left.len,
      fun i => (rest _ (by omega)).trans (left.data i)⟩) ?_,?_⟩
  · rw [vector_length,show p+(n+1) = q by omega]
    exact vector_slice.mpr ⟨right.len,right.data⟩
  · intro z hz
    exact (List.mem_append.mp hz).elim (va z) (vb z)

theorem pair_spec (h : pairReady w a s) :
    ∃ t, Exec w pairProgram s t (pairTime a.n) ∧ slice 23 resultEnc w (solutions a) t ∧
      Outside s t (pairBase a.n) (scratch a.n+2+a.n) := by
  obtain ⟨d,setup,g,mem⟩ := pairSetup_spec h
  have room := h.2.2
  have pa : pairBase a.n = base a.n+1+a.n := rfl
  have pb : base a.n = lastCell a.n+1+a.n := rfl
  have pc : lastCell a.n = 3+a.n*a.n := rfl
  have off : stride a.n = a.n*a.n+1+a.n := rfl
  have pos : colBase (pairBase a.n) a.n = pairBase a.n+a.n*a.n := rfl
  have sp : Space w a.n 3 (pairBase a.n) := ⟨by omega,by omega⟩
  unfold scratch at room
  obtain ⟨e,run,left,inv,frame⟩ := solve_eq sp (by omega) g.toInput g.x (by omega) g.data g.lhs
  have hp := exec_copy (dst := 23) left.ret (by omega : colBase (pairBase a.n) a.n < 2^w)
  have hy := (Frame.saved run.within 22 (by decide)).trans g.y
  have hv := exec_copy (s := e.set 23 (.inl (colBase (pairBase a.n) a.n)))
    (dst := 15) (a := 22) hy (by omega : base a.n+1 < 2^w)
  let u := (e.set 23 (.inl (colBase (pairBase a.n) a.n))).set 15 (.inl (base a.n+1))
  have arg : Bounds u (a.n*a.n) :=
    ⟨(Frame.saved run.within 1 (by decide)).trans g.one,(Frame.saved run.within 2 (by decide)).trans g.len⟩
  have hx : u.regs 20 = .inl (stride a.n) := (Frame.saved run.within 20 (by decide)).trans g.offset
  have mat : u.regs 6 = .inl (pairBase a.n) := (Frame.saved run.within 6 (by decide)).trans g.inv
  have dim : u.regs 14 = .inl a.n := (Frame.saved run.within 14 (by decide)).trans g.dim
  obtain ⟨t,mul,right,rest⟩ := query_spec hx (by omega) arg mat dim (r := base a.n+1) rfl
    (A := a.A⁻¹) (x := a.c) (fun i => inv i)
    (fun i => (frame _ (by omega)).trans (g.rhs i)) (by omega) (by omega : _ < 2^w)
  rw [show pairTime a.n = 13+(solveTime a.n+(1+(1+queryTime a.n))) by unfold pairTime; omega]
  refine ⟨_,setup.seq (run.seq (hp.seq (hv.seq mul))),
    both left right ((Frame.saved mul.within 23 (by decide)).trans rfl) (by omega)
      (fun j hj => rest _ hj) (by omega),?_⟩
  intro i hi
  unfold scratch at hi
  exact (rest _ (by omega)).trans ((frame _ (by unfold scratch; omega)).trans (congrFun mem _))

theorem pair_time : Realizes pairProgram pairReady (slice 23 resultEnc) solutions
    (fun a => pairTime a.n) (fun s t => ∃ a : Two, OutputsSlice s.mem 0 (twoEnc.encode a) ∧
      Outside s t (pairBase a.n) (scratch a.n+2+a.n)) := by
  intro w a s h
  obtain ⟨t,run,ans,rest⟩ := pair_spec h
  exact ⟨_,run.within,ans,a,h.2.1,rest⟩

theorem pair_init (hw : Cslib.WordRAM.logWidth 8 a.n ≤ w) :
    pairReady w a (initial (twoEnc.encode a)) := by
  refine ⟨rfl,initial_slice _,?_⟩
  unfold pairBase base lastCell scratch
  nlinarith [square_space hw]

theorem pair_cubic :
    UniformComputableInOLogWord twoEnc resultEnc solutions (fun a => a.n) (fun n => n^3+1) := by
  apply pair_time.work (k := 8) (c := 130) (by decide) (by decide) (by decide)
    (fun _ _ hw _ => pair_init hw)
  intro a
  rw [pairTime,solve_polynomial,queryTime]
  have := cubic_terms a.n
  omega

theorem pair_run (hw : Cslib.WordRAM.logWidth 8 a.n ≤ w) :
    ExecutesSlice (M := real) w (pairProgram.program 23)
      (.initList (.inl 0) (twoEnc.encode a)) (resultEnc.encode (solutions a)) (pairTime a.n+1) := by
  obtain ⟨t,run,out,_⟩ := pair_spec (pair_init hw)
  exact out.halt run (lt_of_lt_of_le (by decide : pairProgram.size < 2^8)
    (Nat.pow_le_pow_right (by decide) (space_of_width hw).1))

end
end MatrixAlgorithms.Elimination
