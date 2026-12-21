import MatrixAlgorithms.Solve

namespace MatrixAlgorithms.Elimination
open MatrixAlgorithms.Dense Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {n w q p : ℕ} {s d t : D} {A X : Mat n n} {v : Vec n} {k : Fin n}

structure RHS (K : Type := ℝ) extends Square K where
  b : Fin n → K

def rhsEnc (K : Type := ℝ) [Field K] [LinearOrder K] : ValueEncoding (ordered K) (RHS K) :=
  (encProd (squareEnc K) (encList encField)).comap (fun a => (a.toSquare,List.ofFn a.b)) (by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    obtain ⟨rfl,e⟩ := Prod.mk.inj h
    exact congrArg (RHS.mk a) (List.ofFn_injective e))

def solution {K : Type} [Field K] [DecidableEq K] (a : RHS K) : List K :=
  List.ofFn (a.A⁻¹ *ᵥ a.b)

def solveSetup : Block := .seq tableHeader <| .seq (.op (.load 14 0)) <|
  .seq (.op (.alu .wordAdd 15 ![5,1])) <| .seq (.op (.alu .wordAdd 6 ![15,14]))
    (.op (.copy 5 4))

def solveProgram : Block := .seq solveSetup solve
def base (n : ℕ) := lastCell n+1+n

def solveReady : Rep real 24 RHS := fun w a s => s.regs 0 = .inl 0 ∧
  OutputsSlice s.mem 0 (rhsEnc.encode a) ∧ base a.n+scratch a.n+1 < 2^w

theorem solveSetup_spec {a : RHS} (h : solveReady w a s) :
    ∃ e, Exec w solveSetup s e 9 ∧ Input a.n 3 (base a.n) e ∧
      e.regs 15 = .inl (lastCell a.n+1) ∧ Holds s 3 (flat a.A) ∧
      Holds s (lastCell a.n+1) a.b ∧ e.mem = s.mem := by
  obtain ⟨zero,data,room⟩ := h
  obtain ⟨first,second⟩ := MatrixAlgorithms.split (l := tableEnc.encode a.toSquare.table)
    (r := vectorEnc.encode (List.ofFn a.b)) data
  rw [table_length,zero_add] at second
  have input := table_slice.mp first
  have rhs : Holds s (lastCell a.n+1) a.b := (vector_slice.mp second).2
  have off : base a.n = lastCell a.n+1+a.n := rfl
  have endA : lastCell a.n = 3+a.n*a.n := rfl
  have sp : Space w a.n 3 (base a.n) := ⟨by omega,by omega⟩
  have fit := sp.fits.1
  obtain ⟨d,run,g,mem⟩ := header_spec (w := w) zero input (by change 3+a.n*a.n < _; omega)
  have init : ∃ e, Exec w solveSetup s e 9 ∧ Input a.n 3 (base a.n) e ∧
      e.regs 15 = .inl (lastCell a.n+1) ∧ e.mem = s.mem := by
    unfold solveSetup
    refine ⟨_,thenDo 4 run <|
      thenDo 3 (exec_read g.zero ((congrFun mem _).trans input.rows) (Nat.two_pow_pos w)
        (decide_eq_true fit)) <|
      thenDo 2 (exec_wordAdd (u := lastCell a.n) (v := 1) (by exact g.next)
        (by exact g.one) (by omega)) <|
      thenDo 1 (exec_wordAdd (u := lastCell a.n+1) (v := a.n) rfl rfl (by omega))
        (exec_copy (n := 3) (by exact g.first) (by omega)),
      ⟨⟨g.one,g.len⟩,rfl,rfl,rfl⟩,rfl,mem⟩
  obtain ⟨e,start,args,ptr,eq⟩ := init
  exact ⟨_,start,args,ptr,input.data,rhs,eq⟩

theorem computeSolve {a : RHS} (h : solveReady w a s) :
    ∃ t, Exec w solveProgram s t (solveTime a.n+9) ∧
      Solution (a.A⁻¹ *ᵥ a.b) (colBase (base a.n) a.n) t ∧ Holds t (base a.n) (flat a.A⁻¹) ∧
      Outside s t (base a.n) (scratch a.n+1) := by
  obtain ⟨e,start,args,ptr,input,rhs,eq⟩ := solveSetup_spec h
  have room := h.2.2
  have off : base a.n = lastCell a.n+1+a.n := rfl
  have endA : lastCell a.n = 3+a.n*a.n := rfl
  have sp : Space w a.n 3 (base a.n) := ⟨by omega,by omega⟩
  unfold scratch at room
  obtain ⟨t,body,out,inv,rest⟩ := solve_eq sp (by unfold colBase; omega)
    args ptr off.ge (A := a.A) (x := a.b)
    (fun i => (congrFun eq _).trans (input i)) (fun i => (congrFun eq _).trans (rhs i))
  rw [Nat.add_comm]
  exact ⟨_,start.seq body,out,inv,fun i hi => (rest _ hi).trans (congrFun eq _)⟩

theorem solve_time : Realizes solveProgram solveReady (slice 16 vectorEnc) solution
    (fun a => solveTime a.n+9) (fun s t => ∃ a : RHS, OutputsSlice s.mem 0 (rhsEnc.encode a) ∧
      Outside s t (base a.n) (scratch a.n+1)) := by
  intro w a s h
  obtain ⟨t,run,out,_,rest⟩ := computeSolve h
  have room := h.2.2
  unfold scratch at room
  exact ⟨_,run.within,out.answer (by unfold colBase; omega),a,h.2.1,rest⟩

theorem solve_polynomial (n : ℕ) : solveTime n = 48*n^3+37*n^2+27*n+31 := by
  unfold solveTime invTime queryTime
  ring

theorem solve_cubic :
    UniformComputableInOLogWord rhsEnc vectorEnc solution (fun a => a.n) (fun n => n^3+1) := by
  apply solve_time.work (k := 8) (c := 112) (by decide) (by decide) (by decide)
  · intro a w hw _
    refine ⟨rfl,initial_slice _,?_⟩
    unfold scratch base lastCell
    nlinarith [square_space hw]
  · intro a
    rw [solve_polynomial]
    have := cubic_terms a.n
    omega

theorem solve_cast {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : Matrix (Fin n) (Fin n) K) (f : K →+* ℝ) (inv : IsUnit A.det) (b : Fin n → K)
    (hw : Cslib.WordRAM.logWidth 8 n ≤ w) :
    ExecutesSlice (M := real) w (solveProgram.program 16)
      (.initList (.inl 0) (rhsEnc.encode ⟨⟨n,A.map f⟩,f ∘ b⟩))
      (vectorEnc.encode (List.ofFn (f ∘ (gaussJordan A *ᵥ b)))) (solveTime n+10) := by
  rw [solve_map A f inv]
  let a : RHS := ⟨⟨n,A.map f⟩,f ∘ b⟩
  have room : base n+scratch n+1 < 2^w := by
    unfold base lastCell scratch
    nlinarith [square_space hw]
  have h : solveReady w a (initial (rhsEnc.encode a)) := ⟨rfl,initial_slice _,room⟩
  obtain ⟨t,run,out,_⟩ := computeSolve h
  unfold scratch at room
  have pc : solveProgram.size < 2^w :=
    lt_of_lt_of_le (by decide : solveProgram.size < 2^8)
      (Nat.pow_le_pow_right (by decide) (space_of_width hw).1)
  exact (out.answer (by change base n+n*n+1+n < 2^w; omega)).halt run pc

end
end MatrixAlgorithms.Elimination
