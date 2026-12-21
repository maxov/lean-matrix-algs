import NonuniformCut.MeshScan
import NonuniformCut.ScoreInput

/-! Raw inputs to fastScore in the executable sampler. One vertex, radius,
projected vector and distance array determine the complete computation. -/
namespace SC.MeshRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q ArrayAt Block)
open MatrixAlgorithms.Dense

variable {n w : ℕ} {s a b : Scores.State} {d : Fin n → Fin n → ℚ} {v : Fin n → ℚ}
    {r : ℚ} {x : Fin n}

structure Input where
  n : ℕ
  x : Fin n
  r : ℚ
  v : Fin n → ℚ
  d : Fin n → Fin n → ℚ

def encoding : ValueEncoding Q Input :=
  (encProd encWord (encProd Rational.scalar (encProd Rational.vector Rational.vector))).comap
    (fun a => (a.x.val,a.r,List.ofFn a.v,Scores.entries (Matrix.of a.d))) (by
      rintro ⟨n,x,r,v,d⟩ ⟨m,y,q,u,e⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨ix,rfl,hv,hd⟩ := h
      have len : n = m := by simpa using congrArg List.length hv
      subst m
      rw [Fin.ext ix,List.ofFn_injective hv,Matrix.of.injective (Scores.entries_injective hd)])

def header : Block :=
  .seq (.op (.load 11 0)) <| .seq (.op (.const 1 (.word 1))) <| .seq (.op (.load 12 1)) <|
  .seq (.op (.const 2 (.word 2))) <| .seq (.op (.load 2 2)) <|
  .seq (.op (.alu .wordMul 27 ![2,2])) <| .seq (.op (.const 10 (.word 3))) <|
  .seq (.op (.alu .wordAdd 9 ![10,2])) <| .seq (.op (.alu .wordAdd 9 ![9,1])) <|
  .seq (.op (.alu .wordAdd 4 ![9,27])) <| .seq (.op (.alu .wordAdd 5 ![4,2])) <|
  .seq (.op (.alu .wordMul 11 ![2,11])) <| .seq (.op (.alu .wordAdd 11 ![9,11])) <|
  .seq (.op (.const 7 (.rational 1))) <| .seq (.op (.alu .add 8 ![7,7])) <|
  .seq (.op (.alu .add 13 ![8,8])) (.op (.alu .mul 13 ![13,12]))

theorem header_spec (a : Input) (zero : s.regs 0 = .inl 0)
    (cells : OutputsSlice s.mem 0 (encoding.encode a)) (fit : inner a.n+a.n < 2^w) :
    ∃ b, Exec w header s b 17 ∧ Layout b w a.d a.v a.r a.x := by
  change OutputsSlice s.mem 0 (.inl a.x.val :: .inr a.r ::
    (Rational.vector.encode (List.ofFn a.v) ++
      Rational.vector.encode (Scores.entries (Matrix.of a.d)))) at cells
  rw [outputsSlice_cons,outputsSlice_cons] at cells
  obtain ⟨x,r,input⟩ := cells
  obtain ⟨h,v⟩ := splitCells input
  have len : (Rational.vector.encode (List.ofFn a.v)).length = a.n+1 := by
    rw [vectorCells,List.length_cons,List.length_ofFn]
  rw [len,show 0+1+1+(a.n+1) = 3+a.n by omega] at v
  obtain ⟨n,vec⟩ := vectorSlice.mp h
  have t : 3+a.n+1 = table a.n := rfl
  have p : table a.n+a.n*a.n = keys a.n := rfl
  have q : keys a.n+a.n = inner a.n := rfl
  have i := a.x.isLt
  have lt := offset_lt a.x a.x
  refine ⟨_,thenDo 16 (exec_read zero x (by omega) (decide_eq_true (by omega : a.x.val < 2^w))) <|
    thenDo 15 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 14 (exec_read (a := 1) (v := .inr a.r) rfl r (by omega) rfl) <|
    thenDo 13 (exec_word (by omega : 2 < 2^w)) <|
    thenDo 12 (exec_read (a := 2) (v := .inl a.n) rfl n (by omega)
      (decide_eq_true (by omega : a.n < 2^w))) <|
    thenDo 11 (exec_wordMul (i := a.n) (j := a.n) rfl rfl (by omega) (by omega) (by omega)) <|
    thenDo 10 (exec_word (by omega : 3 < 2^w)) <|
    thenDo 9 (exec_wordAdd (u := 3) (v := a.n) rfl rfl (by omega)) <|
    thenDo 8 (exec_wordAdd (u := 3+a.n) (v := 1) rfl rfl (by omega)) <|
    thenDo 7 (exec_wordAdd (u := table a.n) (v := a.n*a.n) rfl rfl (by omega)) <|
    thenDo 6 (exec_wordAdd (u := keys a.n) (v := a.n) rfl rfl (by omega)) <|
    thenDo 5 (exec_wordMul (i := a.n) (j := a.x.val) rfl rfl (by omega) (by omega) (by omega)) <|
    thenDo 4 (exec_wordAdd (u := table a.n) (v := a.n*a.x.val) rfl rfl (by omega)) <|
    thenDo 3 exec_one <| thenDo 2 (exec_add (x := 1) (y := 1) rfl rfl) <|
    thenDo 1 (exec_add (x := 1+1) (y := 1+1) rfl rfl)
      (exec_mul (x := 1+1+(1+1)) (y := a.r) rfl rfl),
    ⟨zero,rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl,?_,rfl,fit,⟨by omega,vec⟩,
      ⟨by omega,(vectorSlice.mp v).2⟩⟩⟩ <;> norm_num [Data.set]

end SC.MeshRAM
