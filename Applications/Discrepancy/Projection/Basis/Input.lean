import Applications.Discrepancy.Projection.Basis.Output

/-! The input consists of the dimensions and the original matrix.
Start the result immediately beyond its last cell. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM
open MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p b w i j k : ℕ} {J : Matrix (Fin n) (Fin d) ℚ} {u : Fin n}
    {S : Finset (Fin n)} {s t a : X}

def base (n d : ℕ) := 3+n*d
def load : Prog :=
  .seq (.op (.load 26 0)) <| .seq (.op (.const 1 (.word 1))) <|
  .seq (.op (.load 27 1)) <| .seq (.op (.const 2 (.word 2))) <|
  .seq (.op (.load 3 2)) <| .seq (.op (.const 28 (.word 3)))
    (.op (.alu .wordAdd 24 ![28,3]))

theorem load_spec (l : Layout w 3 (base n d) n d) (zero : s.regs 0 = .inl 0)
    (cells : OutputsSlice s.mem 0 ((tableEnc ℚ).encode ⟨n,d,J⟩)) :
    ∃ t, Exec w load s t 7 ∧ Args t 3 (base n d) n d ∧ ArrayAt t w 3 (flat J) := by
  change OutputsSlice s.mem 0 (.inl n :: .inl d :: Rational.vector.encode (List.ofFn (flat J))) at cells
  rw [outputsSlice_cons,outputsSlice_cons,vectorSlice] at cells
  obtain ⟨rows,cols,len,mat⟩ := cells
  have fit := l.fit
  unfold workBase start base at fit
  refine ⟨_,thenDo 6 (exec_read zero rows (Nat.two_pow_pos w) (decide_eq_true l.rows)) <|
    thenDo 5 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 4 (exec_read (a := 1) (v := .inl d) rfl (by exact cols) (by omega) (decide_eq_true l.cols)) <|
    thenDo 3 (exec_word (by omega : 2 < 2^w)) <|
    thenDo 2 (exec_read (a := 2) (v := .inl (n*d)) rfl (by exact len) (by omega)
      (decide_eq_true (by omega : n*d < 2^w))) <|
    thenDo 1 (exec_word (by omega : 3 < 2^w))
      (exec_wordAdd (u := 3) (v := n*d) rfl rfl (by omega)),
    ⟨rfl,rfl,rfl,rfl⟩,by omega,mat⟩

def program : Prog := .seq load (.seq choose finish)
def budget (n d : ℕ) := 7+((10+loopCost n d)+8)

def entry : Rep Q 48 (Table ℚ) := fun w a s =>
  s.regs 0 = .inl 0 ∧ OutputsSlice s.mem 0 ((tableEnc ℚ).encode a) ∧ Layout w 3 (base a.m a.n) a.m a.n

theorem realizes : Realizes program entry (slice 24 encoding) (fun a => result a.A)
    (fun a => budget a.m a.n) (fun _ _ => True) := by
  rintro w ⟨n,d,J⟩ s ⟨zero,cells,l⟩
  obtain ⟨a,read,h,g⟩ := load_spec (J := J) l zero cells
  obtain ⟨c,run,post⟩ := choose_spec l h g
  obtain ⟨t,save,out⟩ := finish_spec l post
  exact ⟨_,read.within.seq (run.seq save.within),out,trivial⟩

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM
