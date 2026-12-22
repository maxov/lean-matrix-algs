import Algorithms.Matrix.Sparse.MulVec

open MatrixAlgorithms Cslib.GenericRAM Cslib.GenericRAM.Algebraic

-- Duplicates contribute separately. The dimension n still affects width.
example (a : COO.Input) : COO.mulVec a = List.ofFn (fun i =>
    ∑ j, if i = a.A.row j then a.A.value j * a.x (a.A.col j) else 0) :=
  COO.mulVec_eq a

example (a : COO.Input) {w : ℕ} (hw : Cslib.WordRAM.logWidth 8 (COO.extent a) ≤ w)
    (fit : InputFits w (COO.enc.encode a)) :
    ∃ t, ExecutesSlice (M := real) w (COO.program.program 16)
      (.initList (.inl 0) (COO.enc.encode a)) (vectorEnc.encode (COO.mulVec a)) t ∧
      t ≤ 4*a.m + 16*a.z + 25 :=
  COO.mulVec_run a hw fit

example : UniformComputableInO COO.enc vectorEnc COO.mulVec (fun a => a.m+a.z)
    (· + 1) (fun a w => Cslib.WordRAM.logWidth 8 (COO.extent a) ≤ w) :=
  COO.mulVec_work
