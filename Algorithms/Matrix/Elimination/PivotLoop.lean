import Algorithms.Matrix.Elimination.PivotStage

namespace MatrixAlgorithms.Elimination
open MatrixAlgorithms.Dense Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {n w q p : ℕ} {s d t : D} {A X : Mat n n} {v : Vec n} {k : Fin n}

structure Input (n q p : ℕ) (s : D) : Prop extends Bounds s (n*n) where
  mat : s.regs 5 = .inl q
  inv : s.regs 6 = .inl p
  dim : s.regs 14 = .inl n

/-- If the product is nonzero, all previous pivots were legal.
An invertible input ensures it never vanishes. -/
def Progress (A : Mat n n) (s : D) (q p i : ℕ) (t : D) :=
  Outside s t p (scratch n) ∧ ∃ z X, PivotState n q p i z t ∧ Holds t p (flat X) ∧
    (z ≠ 0 → Reduced A X i) ∧ (IsUnit A.det → z ≠ 0)

def prepareRegs : Block :=
  .seq (.op (.copy 4 6)) <| .seq (.op (.copy 13 14)) <|
  .seq (.op (.alu .wordAdd 18 ![6,2])) <| .seq (.op (.alu .wordAdd 19 ![18,14])) <|
  .seq (.op (.const 17 (.word 0))) <| .op (.const 7 (.rational 1))

def prepare : Block := .seq prepareRegs (update transEntry)

theorem prepare_spec (sp : Space w n q p) (h : Input n q p s) (input : Holds s q (flat A)) :
    ∃ d, Exec w prepare s d (11*(n*n)+9) ∧ Progress A s q p 0 d := by
  obtain ⟨fit,count,room,enough⟩ := sp.fits
  have eq : colBase p n = p+n*n := rfl
  have base : p < 2^w := by omega
  have init : ∃ u, Exec w prepareRegs s u 6 ∧
      PivotState n q p 0 1 u ∧ u.regs 13 = .inl n ∧ u.mem = s.mem := by
    refine ⟨_,thenDo 5 (exec_copy h.inv base) <| thenDo 4 (exec_copy (by exact h.dim) fit) <|
      thenDo 3 (exec_wordAdd (by exact h.inv) (by exact h.len) (by omega : p+n*n < 2^w)) <|
      thenDo 2 (exec_wordAdd rfl (by exact h.dim) room) <|
      thenDo 1 (exec_word (Nat.two_pow_pos _)) exec_one,
      ⟨⟨⟨h.one,h.len⟩,h.mat,h.inv,h.dim,rfl,rfl⟩,rfl,rfl,rfl⟩,rfl,rfl⟩
  obtain ⟨u,run,g,col,mem⟩ := init
  obtain ⟨d,trans,_,x,keep,rest⟩ := trans_spec g.toBounds g.dim col g.base g.mat fit fit sp.sep
    (by omega) (A := A) (fun l => (congrFun mem _).trans (input l))
  rw [show 11*(n*n)+9 = 6+(1+(n*n*11+2)) by omega]
  refine ⟨_,run.seq trans,⟨?_,1,Aᵀ,
    ⟨g.toArgs.keep (fun i hi _ _ _ _ _ => keep i hi),
     (keep 4 (by decide)).trans g.base,(keep 17 (by decide)).trans g.idx,
     (keep 7 (by decide)).trans g.prod⟩,x,fun _ => start A,fun _ => one_ne_zero⟩⟩
  intro j hj
  unfold scratch at hj
  exact (rest _ (by omega)).trans (congrFun mem _)

theorem advance {i : ℕ} (sp : Space w n q p) (input : Holds s q (flat A))
    (h : Progress A s q p i d) (hi : i < n) :
    ∃ t, Exec w stage d t (stageTime n) ∧ Progress A s q p (i+1) t := by
  obtain ⟨rest,z,X,g,data,good,unit⟩ := h
  let k : Fin n := ⟨i,hi⟩
  have sep := sp.sep
  obtain ⟨t,run,h',out,frame⟩ := stage_spec (k := k) sp g (A := A)
    (fun l => (rest _ (by omega)).trans (input l)) data
  exact ⟨_,run,fun j hj => (frame _ hj).trans (rest _ hj),_,_,h',out,
    fun nz => reduce_step_of_ne_zero k (good (left_ne_zero_of_mul nz)) (right_ne_zero_of_mul nz),
    fun inv => mul_ne_zero (unit inv) (pivot inv k (good (unit inv)))⟩

def reduceAll : Block := .seq prepare (.loop (belowLength 17 14) stage)
def reductionTime (n : ℕ) := 11*(n*n)+9+(n*(stageTime n+2)+2)

theorem reduce_spec (sp : Space w n q p) (h : Input n q p s) (input : Holds s q (flat A)) :
    ∃ d, Exec w reduceAll s d (reductionTime n) ∧ Progress A s q p n d := by
  obtain ⟨u,run,init⟩ := prepare_spec sp h input
  obtain ⟨d,loop,out⟩ := scanExact 17 14 sp.fits.1 (Progress A s q p)
    (by rintro i d ⟨_,_,_,g,_⟩; exact ⟨g.idx,g.dim⟩) init (fun _ _ => advance sp input)
  exact ⟨_,run.seq loop,out⟩

end
end MatrixAlgorithms.Elimination
