import Applications.Cut.Nonuniform.Gram.Loop

/-! The input is a matrix and an entry bit bound. Form the polynomial
workspace limit by word arithmetic, before reading the first pivot. -/
namespace SC.GramRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open MatrixAlgorithms.Dense

variable {n m w i p j k t l : ℕ} {s a b : Scores.State} {A : Fin n → Fin n → ℚ}
    {x : Fin n} {q : ℚ} {v : Fin n → ℚ}

def limit (n b : ℕ) := 2*minorBits n b+1

structure Input where
  n : ℕ
  bits : ℕ
  A : Fin n → Fin n → ℚ
  bound : maxPivotDigits (List.finRange n) A ≤ limit n bits

def symmetric (A : Fin n → Fin n → ℚ) (sym : ∀ i j, A i j = A j i)
    (b : ℕ) (small : ∀ i j, Small (A i j) (2^b)) : Input where
  n := n
  bits := b
  A := A
  bound := by
    apply pivot_growth _ _ sym
    simpa using controlled_start A b small

def encoding : ValueEncoding Q Input :=
  (encProd encWord (encProd encWord Rational.vector)).comap
    (fun a => (a.n,a.bits,List.ofFn (flat (Matrix.of a.A)))) (by
      rintro ⟨n,b,A,h⟩ ⟨m,c,B,g⟩ e
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl,rfl,d⟩ := e
      cases Matrix.of.injective (flat_injective (List.ofFn_injective d))
      rfl)

def init : Block :=
  .seq (.op (.load 2 0)) <| .seq (.op (.const 1 (.word 1))) <| .seq (.op (.load 10 1)) <|
  .seq (.op (.const 3 (.word 0))) <| .seq (.op (.const 4 (.word 3))) <|
  .seq (.op (.alu .wordMul 5 ![2,2])) <| .seq (.op (.alu .wordAdd 6 ![4,5])) <|
  .seq (.op (.alu .wordAdd 7 ![6,2])) (.op (.const 9 (.word 0)))

def width (a : Input) := limit a.n a.bits

theorem intermediate (n b : ℕ) :
    n+1+(b*(n*n)+b) ≤ minorBits n b :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos n)

theorem init_spec (a : Input) (zero : s.regs 0 = .inl 0)
    (cells : OutputsSlice s.mem 0 (encoding.encode a)) (fit : top a.n (width a) < 2^w) :
    ∃ b, Exec w init s b 9 ∧ Header b a.n 0 ∧ TableAt b w a.A ∧ b.regs 9 = .inl 0 ∧
      b.regs 10 = .inl a.bits := by
  change OutputsSlice s.mem 0 (.inl a.n :: .inl a.bits ::
    Rational.vector.encode (List.ofFn (flat (Matrix.of a.A)))) at cells
  rw [outputsSlice_cons,outputsSlice_cons] at cells
  obtain ⟨n,b,mat⟩ := cells
  have le : a.bits ≤ width a := by unfold width limit; have := intermediate a.n a.bits; omega
  unfold top floorPtr scratch column at fit
  refine ⟨_,thenDo 8 (exec_read zero n (by omega) (decide_eq_true (by omega : a.n < 2^w))) <|
    thenDo 7 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 6 (exec_read (a := 1) (v := .inl a.bits) rfl b (by omega)
      (decide_eq_true (by omega : a.bits < 2^w))) <|
    thenDo 5 (exec_word (Nat.two_pow_pos w)) <| thenDo 4 (exec_word (by omega : 3 < 2^w)) <|
    thenDo 3 (exec_wordMul (i := a.n) (j := a.n) rfl rfl (by omega) (by omega) (by omega)) <|
    thenDo 2 (exec_wordAdd (u := 3) (v := a.n*a.n) rfl rfl (by omega)) <|
    thenDo 1 (exec_wordAdd (u := column a.n) (v := a.n) rfl rfl (by unfold column; omega))
      (exec_word (Nat.two_pow_pos w)),
    ⟨zero,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨by omega,(vectorSlice.mp mat).2⟩,rfl,rfl⟩

def allocate : Block :=
  .seq (.op (.alu .wordAdd 11 ![2,1])) <| .seq (.op (.alu .wordMul 12 ![10,5])) <|
  .seq (.op (.alu .wordAdd 12 ![12,10])) <| .seq (.op (.alu .wordAdd 12 ![11,12])) <|
  .seq (.op (.alu .wordMul 12 ![12,11])) <| .seq (.op (.alu .wordAdd 12 ![12,12])) <|
  .seq (.op (.alu .wordAdd 12 ![12,1])) <| .seq (.op (.alu .wordMul 12 ![4,12])) <|
  .seq (.op (.alu .wordAdd 8 ![7,12])) <| .seq (.op (.alu .wordAdd 8 ![8,4])) <|
  .seq (.op (.alu .wordMul 12 ![12,5])) (.op (.alu .wordAdd 8 ![8,12]))

theorem allocate_spec {b : ℕ} (h : Header s n 0) (bits : s.regs 10 = .inl b)
    (fit : top n (limit n b) < 2^w) :
    ∃ a, Exec w allocate s a 12 ∧ a.regs 8 = .inl (top n (limit n b)) ∧
      Frame {8,11,12} ∅ s a := by
  have e : top n (limit n b) = floorPtr n (limit n b)+3*limit n b*(n*n) := by unfold top; ring
  rw [e] at fit ⊢
  have r := intermediate n b
  have defn : limit n b = minorBits n b+minorBits n b+1 := by unfold limit; omega
  have room : 3+n*n+n+3*limit n b+3 < 2^w := by
    change floorPtr n (limit n b) < 2^w
    omega
  have run : ∃ a, Exec w allocate s a 12 ∧
      a.regs 8 = .inl (floorPtr n (limit n b)+3*limit n b*(n*n)) := by
    refine ⟨_,thenDo 11 (exec_wordAdd h.dim h.one (by omega)) <|
      thenDo 10 (exec_wordMul (i := b) (j := n*n) (by exact bits) (by exact h.len)
        (by omega) (by omega) (by omega)) <|
      thenDo 9 (exec_wordAdd (u := b*(n*n)) (v := b) rfl (by exact bits) (by omega)) <|
      thenDo 8 (exec_wordAdd (u := n+1) (v := b*(n*n)+b) rfl rfl (by omega)) <|
      thenDo 7 (exec_wordMul (i := n+1+(b*(n*n)+b)) (j := n+1) rfl rfl
        (by omega) (by omega) (by change minorBits n b < 2^w; omega)) <|
      thenDo 6 (exec_wordAdd (u := minorBits n b) (v := minorBits n b) rfl rfl (by omega)) <|
      thenDo 5 (exec_wordAdd (u := minorBits n b+minorBits n b) (v := 1) rfl
        (by exact h.one) (by omega)) <|
      thenDo 4 (exec_wordMul (i := 3) (j := limit n b) (by exact h.base) (by rw [defn]; rfl)
        (by omega) (by omega) (by omega)) <|
      thenDo 3 (exec_wordAdd (u := scratch n) (v := 3*limit n b) (by exact h.buf) rfl
        (by unfold scratch column; omega)) <|
      thenDo 2 (exec_wordAdd (u := scratch n+3*limit n b) (v := 3) rfl (by exact h.base)
        (by unfold scratch column; omega)) <|
      thenDo 1 (exec_wordMul (i := 3*limit n b) (j := n*n) rfl (by exact h.len)
        (by omega) (by omega) (by omega))
        (exec_wordAdd (u := floorPtr n (limit n b)) (v := 3*limit n b*(n*n)) rfl rfl fit),rfl⟩
  obtain ⟨a,run,ptr⟩ := run
  exact ⟨a,run,ptr,Frame.scratch run.within _ (by decide)⟩

end SC.GramRAM
