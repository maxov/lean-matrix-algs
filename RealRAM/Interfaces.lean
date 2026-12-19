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

/-- Separate total layouts may share headers. The joint totality field
ensures every valid data/query pair fits at once. Prepared state is an
internal invariant and need not encode the entire original data. -/
structure Service (P : Problem) (ext : Bool := false) where
  input : Layout P.Data
  request : ∀ d, Layout (P.Query d)
  result : ∀ d, Layout (P.Output d)
  ready : Rep P.Data
  build : Code ext 0
  query : Code ext 0
  setupTime : P.Data → ℕ
  queryTime : ∀ d, P.Query d → ℕ
  total : ∀ d, P.admissible d → ∀ q, P.valid d q → ∃ s, input.holds d s ∧ (request d).holds q s
  setup : ∀ d, P.admissible d → ∀ q, P.valid d q →
    Hoare build (fun s => input.holds d s ∧ (request d).holds q s)
      (fun s => ready d s ∧ (request d).holds q s) (setupTime d)
  run : ∀ d, P.admissible d → ∀ q, P.valid d q →
    Hoare query (fun s => ready d s ∧ (request d).holds q s)
      (fun t => ready d t ∧ ∃ y, P.correct d q y ∧ (result d).holds y t) (queryTime d q)

theorem Service.first {P : Problem} {ext : Bool} (S : Service P ext) (d : P.Data) (hd : P.admissible d)
    (q : P.Query d) (hq : P.valid d q) :
    Hoare (S.build ;; S.query) (fun s => S.input.holds d s ∧ (S.request d).holds q s)
      (fun t => S.ready d t ∧ ∃ y, P.correct d q y ∧ (S.result d).holds y t)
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
