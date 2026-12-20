import MatrixAlgorithms.DenseWork

/-! Richardson input and the persistent state of the outer loop. The input is a dense
matrix-vector instance (initial iterate first), followed by the right-hand side, rate
and iteration count. One temporary vector follows the whole encoding. -/
namespace MatrixAlgorithms.Richardson
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

structure Input where
  n : ℕ
  A : Matrix (Fin n) (Fin n) ℝ
  x : Vec n
  b : Vec n
  rate : ℝ
  k : ℕ

def dense (a : Input) : Dense.Input := ⟨a.n, a.n, a.A, a.x⟩

def tailEnc : ValueEncoding real (List ℝ × ℝ × ℕ) :=
  encProd vectorEnc (encProd encReal encWord)

def enc : ValueEncoding real Input :=
  (encProd Dense.enc tailEnc).comap (fun a => (dense a, List.ofFn a.b, a.rate, a.k)) (by
    rintro ⟨n,A,x,b,c,k⟩ ⟨m,B,y,d,e,l⟩ h
    simp only [dense, Prod.mk.injEq, Dense.Input.mk.injEq] at h
    obtain ⟨⟨rfl, _, hA, hx⟩, hb, rfl, rfl⟩ := h
    rw [eq_of_heq hA, eq_of_heq hx, List.ofFn_injective hb])

instance : RealEncodable Input := ⟨enc⟩

def rhs (a : Input) := Dense.size (dense a) + 1
def tmp (a : Input) := rhs a + a.n + 2
def base (a : Input) := a.n + 3

theorem length (a : Input) : (enc.encode a).length = tmp a := by
  change (Dense.enc.encode (dense a) ++
    (vectorEnc.encode (List.ofFn a.b) ++ (encReal.encode a.rate ++ encWord.encode a.k))).length = _
  rw [List.length_append, Dense.length, List.length_append, vector_length,
    List.length_append, encField_encode, encWord_encode, List.length_singleton, List.length_singleton, tmp, rhs]
  omega

theorem offsets (a : Input) :
    1 + a.n ≤ base a ∧ base a + a.n*(a.n+1) = rhs a ∧
    rhs a + a.n ≤ tmp a ∧ 1 + a.n ≤ tmp a := by
  unfold tmp rhs base Dense.size dense
  dsimp
  omega

/-- The setup reads the two scalars into registers. All persistent registers survive
both the inner products and the vector updates. -/
structure Registers (a : Input) (i : ℕ) (s : D) : Prop extends Bounds s a.n where
  zero : s.regs 0 = .inl 0
  scratch : s.regs 6 = .inl (tmp a)
  eta : s.regs 7 = .inr a.rate
  rows : s.regs 12 = .inl a.n
  bptr : s.regs 15 = .inl (rhs a)
  count : s.regs 16 = .inl a.k
  idx : s.regs 17 = .inl i
  matrix : s.regs 18 = .inl (base a)

structure Fixed (w : ℕ) (a : Input) (i : ℕ) (s : D) : Prop extends Registers a i s where
  lenCell : s.mem 0 = .inl a.n
  mat : Rows s (base a) a.A
  b : Holds s (rhs a) a.b
  room : tmp a + a.n < 2^w
  fits : a.k < 2^w

def live (a : Input) (i : ℕ) : Rep real 24 (Vec a.n) :=
  fun w x s => Fixed w a i s ∧ Holds s 1 x

def pending (a : Input) (i : ℕ) : Rep real 24 (Vec a.n × Vec a.n) :=
  fun w xy s => Fixed w a i s ∧ Holds s 1 xy.1 ∧ Holds s (tmp a) xy.2

/-- Copy a fitting address or counter without arithmetic. -/
theorem copy {s : D} {w n : ℕ} {dst src : Reg} (h : s.regs src = .inl n) (fit : n < 2^w) :
    Exec (M := real) w (.op (.copy dst src)) s (s.set dst (.inl n)) 1 := by
  apply Cslib.Program.Exec.op
  change (Op.copy (M := real) dst src).eval w s = _
  simp [Op.eval, real, model, Data.move, h, admissible, fit]

def setup : Block :=
  .seq Dense.locate <|
  .seq (.op (.copy 18 4)) <| .seq (.op (.copy 15 6)) <|
  .seq (.op (.alu .wordAdd 6 ![6,2])) <| .seq (.op (.load 7 6)) <|
  .seq (.op (.alu .wordAdd 6 ![6,1])) <| .seq (.op (.load 16 6)) <|
  .seq (.op (.alu .wordAdd 6 ![6,1])) (.op (.const 17 (.word 0)))

theorem setup_spec {a : Input} {w : ℕ} {s : D} (h : withSpace enc w a s) :
    ∃ t, Exec w setup s t 19 ∧ live a 0 w a.x t ∧ t.mem = s.mem := by
  obtain ⟨⟨_, fit, rfl⟩, space⟩ := h
  rw [length] at space
  obtain ⟨left, right⟩ := MatrixAlgorithms.split (l := Dense.enc.encode (dense a))
    (r := tailEnc.encode (List.ofFn a.b, a.rate, a.k)) (initial_slice (enc.encode a))
  obtain ⟨len, x, m, mat⟩ := Dense.unpack left
  rw [zero_add, Dense.length] at right
  obtain ⟨hb, tail⟩ := MatrixAlgorithms.split (l := vectorEnc.encode (List.ofFn a.b))
    (r := encReal.encode a.rate ++ encWord.encode a.k) right
  rw [vector_length, encField_encode, encWord_encode, List.cons_append, List.nil_append,
    outputsSlice_cons, outputsSlice_cons] at tail
  have rate : (initial (enc.encode a)).mem (rhs a+a.n) = .inr a.rate := by
    rw [rhs, Nat.add_right_comm]; exact tail.1
  have count : (initial (enc.encode a)).mem (rhs a+a.n+1) = .inl a.k := by
    rw [rhs, Nat.add_right_comm (Dense.size _) 1 a.n]; exact tail.2.1
  have fk : a.k < 2^w := by
    have valid := fit.2 (.inl a.k) (by
      change _ ∈ Dense.enc.encode (dense a) ++ (vectorEnc.encode (List.ofFn a.b) ++
        (encReal.encode a.rate ++ encWord.encode a.k))
      simp)
    exact of_decide_eq_true valid
  have off := offsets a
  have room : tmp a + a.n < 2^w := by omega
  have tmpEq := show tmp a = rhs a + a.n + 2 from rfl
  have rfit : rhs a < 2^w := by omega
  obtain ⟨d, run, reg, mem⟩ := Dense.locate_spec (dense a) rfl len m rfit
  have first := copy (dst := 18) reg.left (by omega : base a < 2^w)
  have bptr := copy (s := d.set 18 (.inl (base a))) (src := 6) (dst := 15) (by exact reg.dest) rfit
  refine ⟨_, run.seq (first.seq (bptr.seq
    ((exec_wordAdd (dst := 6) (a := 6) (b := 2) (u := rhs a) (v := a.n)
      (by exact reg.dest) (by exact reg.len) (by omega)).seq
    ((exec_read (dst := 7) (addr := 6) (v := .inr a.rate) rfl
      (by exact (congrFun mem _).trans rate) (by omega : rhs a + a.n < 2^w) rfl).seq
    ((exec_wordAdd (dst := 6) (a := 6) (b := 1) (u := rhs a + a.n) (v := 1)
      rfl (by exact reg.one) (by omega)).seq
    ((exec_read (dst := 16) (addr := 6) (v := .inl a.k) rfl
      (by exact (congrFun mem _).trans count) (by omega : rhs a + a.n + 1 < 2^w)
      (decide_eq_true fk)).seq
    ((exec_wordAdd (dst := 6) (a := 6) (b := 1) (u := rhs a+a.n+1) (v := 1)
      rfl (by exact reg.one) (by omega)).seq (exec_word (dst := 17) (Nat.two_pow_pos _))))))))),
    ⟨⟨⟨⟨reg.one, reg.len⟩, reg.zero, rfl, rfl, reg.nr, rfl, rfl, rfl, rfl⟩,
      (congrFun mem _).trans len, ?_, ?_, room, fk⟩, ?_⟩, mem⟩
  · exact fun i j => (congrFun mem _).trans (mat i j)
  · exact fun j => (congrFun mem _).trans ((vector_slice.mp hb).2 j)
  · exact fun j => (congrFun mem _).trans (x j)

end
end MatrixAlgorithms.Richardson
