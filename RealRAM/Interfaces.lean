import RealRAM.Graph

/-! Optional two-stage subroutines. The data structure is abstract, but
both its construction and its use must be witnessed by finite code. -/
namespace RealRAM
open Matrix
noncomputable section

structure Problem where
  Data : Type
  Query : Data → Type
  Output : Data → Type
  admissible : Data → Prop
  valid : ∀ d, Query d → Prop
  correct : ∀ d, Query d → Output d → Prop

structure Service (P : Problem) where
  input : Rep P.Data
  request : ∀ d, Rep (P.Query d)
  result : ∀ d, Rep (P.Output d)
  ready : Rep P.Data
  build : Cmd
  query : Cmd
  setupTime : P.Data → ℕ
  queryTime : ∀ d, P.Query d → ℕ
  total : ∀ d, P.admissible d → ∀ q, P.valid d q → ∃ s, input d s ∧ request d q s
  unique : ∀ d, Unambiguous (result d)
  setup : ∀ d, P.admissible d → ∀ q, P.valid d q →
    Triple build (fun s => input d s ∧ request d q s)
      (fun s => ready d s ∧ request d q s) (setupTime d)
  run : ∀ d, P.admissible d → ∀ q, P.valid d q →
    Triple query (fun s => ready d s ∧ request d q s)
      (fun t => ready d t ∧ ∃ y, P.correct d q y ∧ result d y t) (queryTime d q)

theorem Service.first {P : Problem} (S : Service P) (d : P.Data) (hd : P.admissible d)
    (q : P.Query d) (hq : P.valid d q) :
    Triple (S.build ;; S.query) (fun s => S.input d s ∧ S.request d q s)
      (fun t => S.ready d t ∧ ∃ y, P.correct d q y ∧ S.result d y t)
      (S.setupTime d + S.queryTime d q) :=
  (S.setup d hd q hq).seq (S.run d hd q hq)

structure SquareInput where
  n : ℕ
  A : Matrix (Fin n) (Fin n) ℝ

def accuracy (ε : ℝ) : Prop := 0 < ε ∧ ε < 1

/-- Relative residual for consistent systems, with Euclidean norms squared. -/
def linearSolve : Problem where
  Data := SquareInput
  Query d := ℝ × Vec d.n
  Output d := Vec d.n
  admissible _ := True
  valid d q := accuracy q.1 ∧ ∃ z, d.A *ᵥ z = q.2
  correct d q x :=
    let r := d.A *ᵥ x - q.2
    dotProduct r r ≤ q.1 ^ 2 * dotProduct q.2 q.2

/-- Relative Rayleigh quotient guarantee for the largest eigenvalue of a
real symmetric positive semidefinite matrix. -/
def topVector : Problem where
  Data := SquareInput
  Query _ := ℝ
  Output d := Vec d.n
  admissible d := 0 < d.n ∧ d.Aᵀ = d.A ∧ ∀ v, 0 ≤ dotProduct v (d.A *ᵥ v)
  valid _ := accuracy
  correct d ε x := dotProduct x x = 1 ∧ ∀ y, dotProduct y y = 1 →
    (1-ε) * dotProduct y (d.A *ᵥ y) ≤ dotProduct x (d.A *ᵥ x)

structure Network where
  n : ℕ
  m : ℕ
  G : Graph n m

/-- Range-compatible Laplacian solve at a requested relative accuracy.
Every solution representative is covered, without pinning any vertex. -/
def laplacianSolve : Problem where
  Data := Network
  Query d := ℝ × Vec d.n
  Output d := Vec d.n
  admissible _ := True
  valid d q := accuracy q.1 ∧ ∃ z, d.G.lap *ᵥ z = q.2
  correct d q x := ∀ z, d.G.lap *ᵥ z = q.2 →
    d.G.seminorm (x-z) ≤ q.1 * d.G.seminorm z

/-- The edge budget is a parameter of the contract. A client must choose
one for which the service can actually be implemented. -/
def sparsify (cap : Network → ℝ → ℕ) : Problem where
  Data := Network
  Query _ := ℝ
  Output d := Σ m, Graph d.n m
  admissible _ := True
  valid _ := accuracy
  correct d ε H := H.1 ≤ cap d ε ∧ ∀ x,
    (1-ε) * d.G.energy x ≤ H.2.energy x ∧ H.2.energy x ≤ (1+ε) * d.G.energy x

end
end RealRAM
