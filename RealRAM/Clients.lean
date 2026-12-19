import RealRAM.Synthesis

namespace RealRAM.Clients
noncomputable section
open Library Richardson

def addition : Realization pairs sumOut
    (GraphOf fun z => ⟨z.n,z.x + z.y⟩) false := by ram_synth

def innerProduct : Realization pairs scalarOut
    (GraphOf fun z => dotProduct z.x z.y) false := by ram_synth

def addTwice : Realization pairs twiceOut
    (GraphOf fun z => ⟨z.n,fun i => z.x i + 2 * z.y i⟩) false := by ram_synth

theorem addTwice_time :
    ComputableWithin pairs twiceOut (GraphOf VectorAdd.twice) (fun a => 6 + 18 * a.n) := by
  apply addTwice.within
  intro a
  change 3 + 9 * a.n + (3 + 9 * a.n) ≤ _
  ram_bound

variable {F G : Family} (S : System F G)

def squaredProduct (A : Operator F 0) :
    Realization (Bilinear.inputs A.storage) scalarOut
      (GraphOf fun z => let u := A.action z.data z.x; dotProduct u u) false := by
  ram_synth

def solver : Realization (inputs S) outputs (GraphOf (solve S)) false := by
  ram_synth

def explicitSolver := construct S

theorem sameProgram : (solver S).impl.program = (explicitSolver S).impl.program := rfl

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
  ram_bound

theorem sparse_bound (L : Filter (Input Bilinear.Entries Operator.Diag)) :
    ComputableInO (inputs sparseSystem) outputs (GraphOf (solve sparseSystem)) L
      (fun z => (z.k+1)*(z.a.m+z.n+1)) := by
  apply sparseWithin.bigO L _ 40
  intro z
  unfold sparseTime budget
  ram_bound

end
end RealRAM.Clients
