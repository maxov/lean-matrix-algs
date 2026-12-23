import Applications.Cut.Nonuniform.Score.Batch

/-! Two dimensions and three ordinary length-prefixed arrays. In particular,
the trial matrix carries scores only, with no sorted order or candidate cuts. -/
namespace SC.Scores
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic MatrixAlgorithms.Dense
variable {n w p q r : ℕ} {C D : Fin n → Fin n → ℚ} {f : Fin n → ℚ} {s d : State} {t : ℚ}

structure Input where
  m : ℕ
  n : ℕ
  C : Fin n → Fin n → ℚ
  D : Fin n → Fin n → ℚ
  F : Matrix (Fin m) (Fin n) ℚ

def entries {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℚ) := List.ofFn (flat F)

theorem entries_injective {m n : ℕ} : Function.Injective (@entries m n) :=
  fun _ _ h => flat_injective (List.ofFn_injective h)

def input : ValueEncoding Q Input :=
  (encProd encWord (encProd encWord (encProd Rational.vector
    (encProd Rational.vector Rational.vector)))).comap
    (fun a => (a.m,a.n,entries (Matrix.of a.C),entries (Matrix.of a.D),entries a.F)) (by
      rintro ⟨m,n,C,D,F⟩ ⟨u,v,A,B,G⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,c,d,e⟩ := h
      rw [Matrix.of.injective (entries_injective c),Matrix.of.injective (entries_injective d),
        entries_injective e])

def second (n : ℕ) := 3+n*n+1
def scores (n : ℕ) := second n+n*n+1

def setup : Block :=
  .seq (.op (.load 21 0)) <| .seq (.op (.const 1 (.word 1))) <| .seq (.op (.load 2 1)) <|
  .seq (.op (.const 5 (.word 3))) <| .seq (.op (.alu .wordMul 7 ![2,2])) <|
  .seq (.op (.alu .wordAdd 6 ![5,7])) <| .seq (.op (.alu .wordAdd 6 ![6,1])) <|
  .seq (.op (.alu .wordAdd 22 ![6,7])) <| .seq (.op (.alu .wordAdd 22 ![22,1]))
    (.op (.const 8 (.rational 0)))

theorem setup_spec (a : Input) (zero : s.regs 0 = .inl 0)
    (cells : OutputsSlice s.mem 0 (input.encode a))
    (fit : scores a.n + a.m*a.n < 2^w) (rows : a.m < 2^w) (cols : a.n < 2^w) :
    ∃ d, Exec w setup s d 10 ∧ Trials d w 3 (second a.n) (scores a.n) a.C a.D a.F ∧
      d.regs 21 = .inl a.m := by
  change OutputsSlice s.mem 0 (.inl a.m :: .inl a.n ::
    (Rational.vector.encode (entries (Matrix.of a.C)) ++
    (Rational.vector.encode (entries (Matrix.of a.D)) ++ Rational.vector.encode (entries a.F)))) at cells
  rw [outputsSlice_cons,outputsSlice_cons] at cells
  obtain ⟨m,n,all⟩ := cells
  obtain ⟨c,rest⟩ := splitCells all
  obtain ⟨d,f⟩ := splitCells rest
  have len (A : Fin a.n → Fin a.n → ℚ) :
      (Rational.vector.encode (entries (Matrix.of A))).length = a.n*a.n+1 := by
    rw [entries,vectorCells,List.length_cons,List.length_ofFn]
  rw [len,show 0+1+1+(a.n*a.n+1) = 3+a.n*a.n by omega] at d f
  rw [len,show 3+a.n*a.n+(a.n*a.n+1) = second a.n+a.n*a.n by unfold second; omega] at f
  have hC := (vectorSlice.mp c).2
  have hD := (vectorSlice.mp d).2
  have hF := (vectorSlice.mp f).2
  have off := show second a.n+a.n*a.n+1 = scores a.n from rfl
  have mid := show 3+a.n*a.n+1 = second a.n from rfl
  refine ⟨_,thenDo 9 (exec_read zero m (by omega) (decide_eq_true rows)) <|
    thenDo 8 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 7 (exec_read (a := 1) (v := .inl a.n) rfl (by exact n) (by omega) (decide_eq_true cols)) <|
    thenDo 6 (exec_word (by omega : 3 < 2^w)) <|
    thenDo 5 (exec_wordMul (i := a.n) (j := a.n) rfl rfl cols cols (by omega)) <|
    thenDo 4 (exec_wordAdd (u := 3) (v := a.n*a.n) rfl rfl (by omega)) <|
    thenDo 3 (exec_wordAdd (u := 3+a.n*a.n) (v := 1) rfl rfl (by omega)) <|
    thenDo 2 (exec_wordAdd (u := second a.n) (v := a.n*a.n) rfl rfl (by omega)) <|
    thenDo 1 (exec_wordAdd (u := second a.n+a.n*a.n) (v := 1) rfl rfl (by omega)) exec_zero,
    ⟨⟨rfl,rfl,rfl,rfl,rfl,⟨by omega,hC⟩,⟨by omega,hD⟩⟩,rfl,zero,rfl,rows,⟨fit,hF⟩⟩,rfl⟩

end SC.Scores
