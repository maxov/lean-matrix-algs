import Applications.Cut.Nonuniform.Mesh.Scan
import Applications.Cut.Nonuniform.Score.Input

/-! Raw inputs to fastScore in the executable sampler. One vertex, radius,
projected vector and distance array determine the complete computation. -/
namespace SC.MeshRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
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

def layout : Block :=
  .seq (.op (.alu .wordMul 27 ![2,2])) <| .seq (.op (.const 10 (.word 3))) <|
  .seq (.op (.alu .wordAdd 9 ![10,2])) <| .seq (.op (.alu .wordAdd 9 ![9,1])) <|
  .seq (.op (.alu .wordAdd 4 ![9,27])) <| .seq (.op (.alu .wordAdd 5 ![4,2])) <|
  .seq (.op (.alu .wordMul 11 ![2,11])) <| .seq (.op (.alu .wordAdd 11 ![9,11])) <|
  .seq (.op (.const 7 (.rational 1))) <| .seq (.op (.alu .add 8 ![7,7])) <|
  .seq (.op (.alu .add 13 ![8,8])) (.op (.alu .mul 13 ![13,12]))

theorem layout_spec (zero : s.regs 0 = .inl 0) (one : s.regs 1 = .inl 1)
    (dim : s.regs 2 = .inl n) (index : s.regs 11 = .inl x.val) (radius : s.regs 12 = .inr r)
    (vec : ArrayAt s w 3 v) (mat : ArrayAt s w (table n) (flat (Matrix.of d)))
    (fit : inner n+n < 2^w) :
    ∃ b, Exec w layout s b 12 ∧ Layout b w d v r x := by
  have t : 3+n+1 = table n := rfl
  have p : table n+n*n = keys n := rfl
  have q : keys n+n = inner n := rfl
  have lt := offset_lt x x
  refine ⟨_,
    thenDo 11 (exec_wordMul (i := n) (j := n) dim dim (by omega) (by omega) (by omega)) <|
    thenDo 10 (exec_word (by omega : 3 < 2^w)) <|
    thenDo 9 (exec_wordAdd (u := 3) (v := n) rfl (by exact dim) (by omega)) <|
    thenDo 8 (exec_wordAdd (u := 3+n) (v := 1) rfl (by exact one) (by omega)) <|
    thenDo 7 (exec_wordAdd (u := table n) (v := n*n) rfl rfl (by omega)) <|
    thenDo 6 (exec_wordAdd (u := keys n) (v := n) rfl (by exact dim) (by omega)) <|
    thenDo 5 (exec_wordMul (i := n) (j := x.val) (by exact dim) (by exact index) (by omega) (by omega) (by omega)) <|
    thenDo 4 (exec_wordAdd (u := table n) (v := n*x.val) rfl rfl (by omega)) <|
    thenDo 3 exec_one <| thenDo 2 (exec_add (x := 1) (y := 1) rfl rfl) <|
    thenDo 1 (exec_add (x := 1+1) (y := 1+1) rfl rfl)
      (exec_mul (x := 1+1+(1+1)) (y := r) rfl (by exact radius)),
    ⟨zero,one,dim,rfl,rfl,rfl,?_,rfl,rfl,rfl,radius,?_,rfl,fit,vec.keep rfl,mat.keep rfl⟩⟩ <;>
    norm_num [Data.set]

def readInput : Block :=
  .seq (.op (.load 11 0)) <| .seq (.op (.const 1 (.word 1))) <| .seq (.op (.load 12 1)) <|
  .seq (.op (.const 2 (.word 2))) (.op (.load 2 2))

def header : Block := .seq readInput layout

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
  have start : ∃ b, Exec w readInput s b 5 ∧ b.regs 0 = .inl 0 ∧
      b.regs 1 = .inl 1 ∧ b.regs 2 = .inl a.n ∧ b.regs 11 = .inl a.x.val ∧
      b.regs 12 = .inr a.r ∧ b.mem = s.mem := by
    exact ⟨_,thenDo 4 (exec_read zero x (by omega) (decide_eq_true (by omega : a.x.val < 2^w))) <|
      thenDo 3 (exec_word (by omega : 1 < 2^w)) <|
      thenDo 2 (exec_read (a := 1) (v := .inr a.r) rfl r (by omega) rfl) <|
      thenDo 1 (exec_word (by omega : 2 < 2^w))
        (exec_read (a := 2) (v := .inl a.n) rfl n (by omega)
          (decide_eq_true (by omega : a.n < 2^w))),zero,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨b,start,z,o,dim,idx,rad,mem⟩ := start
  obtain ⟨c,run,out⟩ := layout_spec (d := a.d) (v := a.v) (x := a.x) z o dim idx rad
    ⟨by omega,by rw [mem]; exact vec⟩ ⟨by omega,by rw [mem]; exact (vectorSlice.mp v).2⟩ fit
  exact ⟨_,start.seq run,out⟩

end SC.MeshRAM
