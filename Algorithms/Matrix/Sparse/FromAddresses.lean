import Algorithms.Machine.Memory.Scratch
import Algorithms.Matrix.Sparse.DecodeRecords

/-! Read a count followed by strided address pairs and field values.
Once decoded into scratch the original source may be overwritten. -/
noncomputable section
namespace MatrixAlgorithms.COO.Stream
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {V W : Type} {row : V → ℕ} {col : W → ℕ} {xs : List (V × W × ℝ)}
    {p q w a d j k : ℕ} {s : D}

def readAddresses (p q a d : ℕ) : Block :=
  .seq (.op (.const 3 (.word p))) <| .seq (.op (.load 2 3)) <|
  .seq (.op (.alu .wordAdd 3 ![3,1])) <| .seq (.op (.const 4 (.word q))) <|
  .seq (.op (.const 5 (.word 3))) <| .seq (.op (.alu .wordMul 6 ![2,5])) <|
  .seq (.op (.alu .wordAdd 6 ![3,6])) <| .seq (.op (.const 7 (.word a))) (.op (.const 8 (.word d)))

def fromAddresses (p q dst a d : ℕ) : Block :=
  .seq (readAddresses p q a d) <| .seq decodeRecords <|
  .seq (.op (.const 3 (.word q))) <| .seq (.op (.const 4 (.word dst))) fromRecords

theorem fromAddresses_size (p q dst a d : ℕ) :
    (fromAddresses p q dst a d).size = (fromAddresses 0 0 0 0 0).size := by rfl

theorem fromAddresses_spec {dst : ℕ} (one : s.regs 1 = .inl 1)
    (pos : 0 < d) (base : a < 2^w) (wide : d < 2^w)
    (rows : ∀ x ∈ xs, a+d*row x.1 < 2^w) (cols : ∀ x ∈ xs, a+d*col x.2.1 < 2^w)
    (fit : p+1+xs.length*3 < 2^w) (room : q+xs.length*3 < 2^w)
    (space : dst+3*xs.length+3 < 2^w)
    (after : p+1+xs.length*3 ≤ q) (sep : dst+3*xs.length+3 ≤ q)
    (data : OutputsSlice s.mem p (.inl xs.length ::
      xs.flatMap (entry (encoded a d row) (encoded a d col)))) :
    ∃ t, ExecWithin w (fromAddresses p q dst a d) s t (39*xs.length+34) ∧
      OutputsSlice t.mem dst (triplesEnc.encode (numbered row col xs)) ∧
      (∀ i, i < dst ∨ q+xs.length*3 ≤ i → t.mem i = s.mem i) := by
  obtain ⟨size,buf⟩ := outputsSlice_cons.mp data
  let u := (((((((((s.set 3 (.inl p)).set 2 (.inl xs.length)).set 3 (.inl (p+1))).set 4
    (.inl q)).set 5 (.inl 3)).set 6 (.inl (xs.length*3))).set 6
    (.inl (p+1+xs.length*3))).set 7 (.inl a)).set 8 (.inl d))
  have run : Exec w (readAddresses p q a d) s u 9 := by
    unfold readAddresses
    exact thenDo 8 (exec_word (by omega : p < 2^w)) <|
      thenDo 7 (exec_read (a := p) (v := .inl xs.length) rfl size (by omega)
        (decide_eq_true (by omega : xs.length < 2^w))) <|
      thenDo 6 (exec_wordAdd (u := p) (v := 1) rfl one (by omega)) <|
      thenDo 5 (exec_word (by omega : q < 2^w)) <|
      thenDo 4 (exec_word (by omega : 3 < 2^w)) <|
      thenDo 3 (exec_wordMul (i := xs.length) (j := 3) rfl rfl (by omega) (by omega) (by omega)) <|
      thenDo 2 (exec_wordAdd (u := p+1) (v := xs.length*3) rfl rfl fit) <|
      thenDo 1 (exec_word base) (exec_word wide)
  obtain ⟨v,go,ok,_,recData,preserve⟩ := decodeRecords_spec (s := u) (p := p+1) (q := q)
    ⟨one,rfl,rfl⟩ rfl rfl rfl pos wide rows cols fit room (.inl after) buf
  have len : v.regs 2 = .inl xs.length := (Frame.saved go 2 rfl).trans (by rfl)
  have move := exec_word (s := v) (dst := 3) (by omega : q < 2^w)
  have dest := exec_word (s := v.set 3 (.inl q)) (dst := 4) (by omega : dst < 2^w)
  have bound {i : ℕ} (hi : a+d*i < 2^w) : i < 2^w :=
    (Nat.le_mul_of_pos_left i pos).trans_lt (by omega)
  obtain ⟨t,write,out,_,fr⟩ := fromRecords_spec (s := (v.set 3 (.inl q)).set 4 (.inl dst))
    (row := row) (col := col) (xs := xs) ⟨ok.one,len⟩ rfl rfl
    (fun x hx => bound (rows x hx)) (fun x hx => bound (cols x hx)) room space (.inl sep) recData
  refine ⟨t,(run.within.seq (go.seq (move.within.seq (dest.within.seq write)))).mono (by omega),
    out,fun i hi => (fr i (by omega)).trans (preserve i (by omega))⟩

end MatrixAlgorithms.COO.Stream
