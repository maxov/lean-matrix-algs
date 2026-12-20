import MatrixAlgorithms.Banked.RichardsonProof
import MatrixAlgorithms.Banked.CallTrace

namespace RealRAM.Clients
noncomputable section
open Richardson

def addition := VectorAdd.algorithm.realize
def innerProduct := (Dot.algorithm 1 2 4 (by decide) (by decide) (by decide)).realize
def addTwice := VectorAdd.twiceAlgorithm.realize

theorem addTwice_time :
    ComputableWithin VectorAdd.inputs (vectorLayout 4) (GraphOf VectorAdd.twice)
      (fun a => 6 + 18 * a.n) := VectorAdd.twiceComputable

variable {F G : Family} (S : System F G)

def squaredProduct (A : Operator F 0) :=
  Dot.square.realize.comp A.matVec.realize

abbrev solver := construct S

theorem solver_time (a b : Input F G → ℕ)
    (ha : ∀ z i, i < z.k → S.A.cost z.a
      (richardson (S.A.action z.a) (S.B.action z.d) z.b z.x z.η i) ≤ a z)
    (hb : ∀ z i, i < z.k → S.B.cost z.d (z.b - S.A.action z.a
      (richardson (S.A.action z.a) (S.B.action z.d) z.b z.x z.η i)) ≤ b z) :
    ComputableWithin (inputs S) outputs (GraphOf (solve S)) (fun z => budget z (a z) (b z)) :=
  (solver S).within (fun z => envelope S z _ _ (ha z) (hb z))

theorem dense_bound (L : Filter (Input Dense.Mat Operator.Diag)) :
    ComputableInO (inputs denseSystem) outputs (GraphOf (solve denseSystem)) L
      (fun z => (z.k+1)*(z.n^2+z.n+1)) := by
  apply denseWithin.bigO L _ 40
  intro z
  unfold denseTime budget
  ring_nf; omega

theorem sparse_bound (L : Filter (Input Bilinear.Entries Operator.Diag)) :
    ComputableInO (inputs sparseSystem) outputs (GraphOf (solve sparseSystem)) L
      (fun z => (z.k+1)*(z.a.m+z.n+1)) := by
  apply sparseWithin.bigO L _ 40
  intro z
  unfold sparseTime budget
  ring_nf; omega

end
end RealRAM.Clients
