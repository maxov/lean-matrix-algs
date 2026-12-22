import Algorithms.Matrix.Sparse.MulVec

open MatrixAlgorithms Cslib.GenericRAM Cslib.GenericRAM.Algebraic

-- Project the exact cost and a preservation fact from the same execution.
example (a : COO.Input) {w : ℕ} (s : D) (zero : s.regs 0 = .inl 0)
    (input : OutputsSlice s.mem 0 (COO.enc.encode a))
    (fit : COO.size a + 1 + a.m < 2^w) :
    ∃ t, Exec w COO.program s t (4*a.m+16*a.z+24) ∧
      ∀ j < COO.size a, t.mem j = s.mem j := by
  obtain ⟨t,run,_,outside⟩ := COO.mulVec_call a zero input fit
  exact ⟨t,run,fun j hj => outside j (Or.inl hj)⟩

-- With room for labels the same input also gives an exact through-halt run.
example (a : COO.Input) {w : ℕ} (s : D) (zero : s.regs 0 = .inl 0)
    (input : OutputsSlice s.mem 0 (COO.enc.encode a))
    (wide : 8 ≤ w) (fit : COO.size a + 1 + a.m < 2^w) :
    ExecutesSlice (M := real) w (COO.program.program 16) ⟨0,s⟩
      (vectorEnc.encode (COO.mulVec a)) (4*a.m+16*a.z+25) :=
  COO.mulVec_exact a zero input wide fit
