import Algorithms.Matrix.Sparse.RecordColumn

/-! Turn an interleaved stream of sparse triples into the three
length-prefixed coordinate arrays. The records survive the copy. -/
noncomputable section
namespace MatrixAlgorithms.COO.Stream
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {V W : Type} {row : V → ℕ} {col : W → ℕ} {xs : List (V × W × ℝ)}
    {p q w : ℕ} {s : D}

def convert : Block := .seq (column 0) (.seq (column 1) (column 2))

theorem convert_spec (h : Source row col xs q s) (dst : s.regs 4 = .inl p)
    (rows : ∀ x ∈ xs, row x.1 < 2^w) (cols : ∀ x ∈ xs, col x.2.1 < 2^w)
    (fit : q+xs.length*3 < 2^w) (space : p+3*xs.length+3 < 2^w)
    (sep : p+3*xs.length+3 ≤ q ∨ q+xs.length*3 ≤ p) :
    ∃ t, ExecWithin w convert s t (21*xs.length+18) ∧
      OutputsSlice t.mem p (triplesEnc.encode (numbered row col xs)) ∧
      t.regs 4 = .inl (p+3*xs.length+3) ∧ Outside s t p (3*xs.length+3) := by
  have wide : 3 < 2^w := by omega
  have left := column_spec (row := row) (col := col) 0 (fun x => .inl (row x.1)) (fun _ => rfl)
    (fun x hx => decide_eq_true (rows x hx)) fit space wide sep
  have middle := column_spec (row := row) (col := col) 1 (fun x => .inl (col x.2.1)) (fun _ => rfl)
    (fun x hx => decide_eq_true (cols x hx)) fit space wide sep
  have right := column_spec (row := row) (col := col) 2 (fun x => .inr x.2.2) (fun _ => rfl)
    (fun _ _ => rfl) fit space wide sep
  have writer := left.seq (middle.seq right)
  rw [← List.append_assoc,← numbered_cells] at writer
  obtain ⟨t,run,_,endAt,out,fr⟩ := writer p s le_rfl (by rw [numbered_length]; omega) h dst
  rw [numbered_length] at endAt fr
  exact ⟨t,run.mono (by omega),out,by rwa [← Nat.add_assoc] at endAt,fr⟩

def fromRecords : Block :=
  .seq (.op (.const 7 (.word 3))) <| .seq (.op (.alu .wordMul 6 ![2,7])) <|
    .seq (.op (.alu .wordAdd 6 ![3,6])) convert

theorem fromRecords_spec (head : Bounds s xs.length) (src : s.regs 3 = .inl q) (dst : s.regs 4 = .inl p)
    (rows : ∀ x ∈ xs, row x.1 < 2^w) (cols : ∀ x ∈ xs, col x.2.1 < 2^w)
    (fit : q+xs.length*3 < 2^w) (space : p+3*xs.length+3 < 2^w)
    (sep : p+3*xs.length+3 ≤ q ∨ q+xs.length*3 ≤ p)
    (data : OutputsSlice s.mem q (xs.flatMap (entry row col))) :
    ∃ t, ExecWithin w fromRecords s t (21*xs.length+21) ∧
      OutputsSlice t.mem p (triplesEnc.encode (numbered row col xs)) ∧
      t.regs 4 = .inl (p+3*xs.length+3) ∧ Outside s t p (3*xs.length+3) := by
  have size := exec_word (s := s) (dst := 7) (by omega : 3 < 2^w)
  have mul := exec_wordMul (s := s.set 7 (.inl 3)) (a := 2) (b := 7) (dst := 6)
    (i := xs.length) (j := 3) head.len rfl (by omega) (by omega) (by omega : xs.length*3 < 2^w)
  let d := (s.set 7 (.inl 3)).set 6 (.inl (xs.length*3))
  have inc := exec_wordAdd (x := d) (a := 3) (b := 6) (dst := 6) (u := q) (v := xs.length*3) src rfl fit
  have h : Source row col xs q (d.set 6 (.inl (q+xs.length*3))) :=
    ⟨⟨head.one,head.len⟩,src,rfl,rfl,data⟩
  obtain ⟨t,go,out,endAt,fr⟩ := convert_spec h dst rows cols fit space sep
  exact ⟨t,(size.within.seq (mul.within.seq (inc.within.seq go))).mono (by omega),out,endAt,fr⟩

end MatrixAlgorithms.COO.Stream
