import Algorithms.Matrix.Operator.Plans

open MatrixAlgorithms MatrixAlgorithms.Operator

-- Compose a dense outer matrix with a sparse inner matrix.
variable {m k n : ℕ} (a : Dense.Mat m k) (b : Entries k n) (x : Vec n)

example : (rows.plan.comp triples.plan).action (Chain.of a b) x =
    a.mulVec (b.2.matrix.mulVec x) := rfl

example : (rows.plan.comp triples.plan).cost (Chain.of a b) x =
    4*k + 16*b.1 + 15 + (m*(9*k+11)+7) + 7*m + 60 := by
  simp [Chain.of]

-- This application can use a nonzero scratch allocation.
example (z : Application (Chain Dense.Mat Entries)) {w : ℕ}
    (wide : (rows.plan.comp triples.plan).width z ≤ w) :
    ∃ t, Cslib.GenericRAM.ExecutesSlice (M := Cslib.GenericRAM.Algebraic.real) w
      ((rows.plan.comp triples.plan).program.program 16)
      (.initList (.inl 0) ((rows.plan.comp triples.plan).encoding.encode z))
      (vectorEnc.encode ((rows.plan.comp triples.plan).result z)) t ∧
      t ≤ (rows.plan.comp triples.plan).cost z.a z.x + 14 :=
  (rows.plan.comp triples.plan).query_run z wide
