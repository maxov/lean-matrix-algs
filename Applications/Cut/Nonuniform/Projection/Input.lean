import Applications.Cut.Nonuniform.Projection.Table

/-! The matrix layout is exactly the one returned by GramRAM.table.
The tape is a length-prefixed Boolean vector in coordinate order. -/
namespace SC.Project
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open MatrixAlgorithms.Dense

variable {n m w p q r i t : ℕ} {s a b : Scores.State} {v : Fin n → Fin m → ℚ}
    {e : Fin m → Bool} {x y : Fin n}

structure Input where
  n : ℕ
  m : ℕ
  v : Fin n → Fin m → ℚ
  e : Fin m → Bool

abbrev bits : ValueEncoding Q (List Bool) := encList encBool

def encoding : ValueEncoding Q Input :=
  (encProd (tableEnc ℚ) bits).comap
    (fun a => (⟨a.m,a.n,matrix a.v⟩,List.ofFn a.e)) (by
      rintro ⟨n,m,v,e⟩ ⟨b,c,u,f⟩ eq
      obtain ⟨t,l⟩ := Prod.mk.inj eq
      have m' : m = c := congrArg Table.m t
      have n' : n = b := congrArg Table.n t
      subst c b
      have h : matrix v = matrix u := by simpa using t
      have g : v = u := by funext i j; exact congrArg (fun A => A j i) h
      rw [g,show e = f from List.ofFn_injective l])

theorem bits_cells (e : Fin m → Bool) :
    bits.encode (List.ofFn e) = .inl m :: List.ofFn (fun u => Sum.inl (β := ℚ) (e u).toNat) := by
  have h : (encBool (K := ℚ) (less := fun x y => some (decide (x < y)))).encode =
      (fun x => [Sum.inl (β := ℚ) x.toNat]) := funext fun x => encBool_encode x
  simp only [bits,encList_encode,List.length_ofFn,h,← List.map_eq_flatMap,List.map_ofFn,
    Function.comp_def]

def tape (m n : ℕ) := 3+m*n+1
def result (m n : ℕ) := tape m n+m
def volume (n m : ℕ) := result m n+1+n+n*n

def header : Block :=
  .seq (.op (.load 3 0)) <| .seq (.op (.const 1 (.word 1))) <| .seq (.op (.load 2 1)) <|
  .seq (.op (.const 4 (.word 3))) <| .seq (.op (.alu .wordMul 8 ![2,2])) <|
  .seq (.op (.alu .wordMul 5 ![3,2])) <| .seq (.op (.alu .wordAdd 5 ![4,5])) <|
  .seq (.op (.alu .wordAdd 5 ![5,1])) <| .seq (.op (.const 7 (.rational 1))) <|
  .seq (.op (.alu .wordAdd 10 ![5,3])) <| .seq (.op (.alu .wordAdd 6 ![10,1])) <|
  .seq (.op (.alu .wordAdd 9 ![6,2])) (.op (.alu .wordAdd 11 ![2,8]))

theorem header_spec (a : Input) (zero : s.regs 0 = .inl 0)
    (cells : OutputsSlice s.mem 0 (encoding.encode a)) (fit : volume a.n a.m < 2^w) :
    let r := result a.m a.n
    ∃ b, Exec w header s b 13 ∧ InputAt b w 3 a.v ∧ TapeAt b w (tape a.m a.n) a.e ∧
      b.regs 6 = .inl (r+1) ∧ b.regs 8 = .inl (a.n*a.n) ∧ b.regs 9 = .inl (r+1+a.n) ∧
      b.regs 10 = .inl r ∧ b.regs 11 = .inl (a.n+a.n*a.n) := by
  change OutputsSlice s.mem 0 (.inl a.m :: .inl a.n ::
    (Rational.vector.encode (List.ofFn (flat (matrix a.v))) ++ bits.encode (List.ofFn a.e))) at cells
  rw [outputsSlice_cons,outputsSlice_cons] at cells
  obtain ⟨m,n,data⟩ := cells
  obtain ⟨v,e⟩ := splitCells data
  rw [vectorCells,List.length_cons,List.length_ofFn,bits_cells,outputsSlice_cons] at e
  have bit (j : Fin a.m) :
      s.mem (tape a.m a.n+j.val) = .inl (a.e j).toNat := by
    have eq : 0+1+1+(a.m*a.n+1)+1 = tape a.m a.n := by unfold tape; omega
    simpa [eq] using e.2 j.val (by simp)
  unfold volume result tape at fit
  refine ⟨_,thenDo 12 (exec_read zero m (by omega) (decide_eq_true (by omega : a.m < 2^w))) <|
    thenDo 11 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 10 (exec_read (a := 1) (v := .inl a.n) rfl n (by omega)
      (decide_eq_true (by omega : a.n < 2^w))) <|
    thenDo 9 (exec_word (by omega : 3 < 2^w)) <|
    thenDo 8 (exec_wordMul (i := a.n) (j := a.n) rfl rfl (by omega) (by omega) (by omega)) <|
    thenDo 7 (exec_wordMul (i := a.m) (j := a.n) rfl rfl (by omega) (by omega) (by omega)) <|
    thenDo 6 (exec_wordAdd (u := 3) (v := a.m*a.n) rfl rfl (by omega)) <|
    thenDo 5 (exec_wordAdd (u := 3+a.m*a.n) (v := 1) rfl rfl (by omega)) <| thenDo 4 exec_one <|
    thenDo 3 (exec_wordAdd (u := tape a.m a.n) (v := a.m) rfl rfl (by unfold tape; omega)) <|
    thenDo 2 (exec_wordAdd (u := result a.m a.n) (v := 1) rfl rfl (by unfold result tape; omega)) <|
    thenDo 1 (exec_wordAdd (u := result a.m a.n+1) (v := a.n) rfl rfl (by unfold result tape; omega))
      (exec_wordAdd (u := a.n) (v := a.n*a.n) rfl rfl (by omega)),
    ⟨rfl,rfl,rfl,rfl,by omega,by omega,by omega,(vectorSlice.mp v).2⟩,
    ⟨rfl,rfl,by unfold tape; omega,bit⟩,rfl,rfl,rfl,rfl,rfl⟩

end SC.Project
