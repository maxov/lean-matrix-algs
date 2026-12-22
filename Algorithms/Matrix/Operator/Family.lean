import Algorithms.Matrix.Operator.Service
import Algorithms.Matrix.RowMajor.Theory

/-!
# Operators that write only their result

Use `rows`, `triples`, `diagonal` or `unit` for a single stored operator.
`Family.correct` gives the query contract at arbitrary bases. For nesting
import `Algorithms.Matrix.Operator.Plans` and lift a leaf with `Family.plan`.
-/
namespace MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

abbrev Shape := ℕ → ℕ → Type

/-- Additional scratch for an independent temporary vector. -/
def extra (reuse : Bool) (m : ℕ) := if reuse then 0 else m

/-- Only the persistent representation is needed to locate arguments.
It can be shared by operators with different workspace requirements. -/
structure Storage (F : Shape) where
  cells : ∀ {m n}, F m n → Cells
  inj : ∀ {m n}, Function.Injective (@cells m n)

/-- Bundle the uniform code and its per-datum proofs. The concrete data
types and both dimensions are independent of this bundle. -/
structure Family (F : Shape) extends Storage F where
  action : ∀ {m n}, F m n → Vec n →ₗ[ℝ] Vec m
  cost : ∀ {m n}, F m n → Vec n → ℕ
  code : Block
  correct : ∀ {m n} (a : F m n), Implements code (cells a) (action a) (cost a)

instance {F : Shape} : Coe (Family F) (Storage F) := ⟨Family.toStorage⟩

def rows : Family Dense.Mat where
  cells A := (encList vectorEnc).encode (Dense.rows A)
  inj := by
    intro m n A B eq
    have h := List.ofFn_injective ((encList vectorEnc).injective eq)
    exact Matrix.ext fun i j => congrFun (List.ofFn_injective (congrFun h i)) j
  action A := A.mulVecLin
  cost {m n} _ _ := m*(9*n+11)+7
  code := dense
  correct := dense_spec

abbrev Entries (m n : ℕ) := Σ z, COO m n z

def triples : Family Entries where
  cells a := COO.triplesEnc.encode a.2.triples
  inj := by
    rintro m n ⟨z,A⟩ ⟨l,B⟩ eq
    have h := COO.triplesEnc.injective eq
    have same : z = l := by simpa [COO.triples] using congrArg (fun t => t.2.2.length) h
    subst l
    dsimp only at h
    rw [COO.triples_injective h]
  action a := a.2.matrix.mulVecLin
  cost {m _} a _ := 4*m+16*a.1+15
  code := sparse
  correct a := sparse_spec a.2

structure Diag (m n : ℕ) where
  square : m = n
  values : Vec m

def diagonal : Family Diag where
  cells d := vectorEnc.encode (List.ofFn d.values)
  inj := by
    rintro m n ⟨rfl,x⟩ ⟨_,y⟩ eq
    have h : x = y := List.ofFn_injective (vectorEnc.injective eq)
    subst y
    rfl
  action d := d.square ▸ (Matrix.diagonal d.values).mulVecLin
  cost {m _} _ _ := 10*m+4
  code := diag
  correct := by
    rintro m n ⟨rfl,v⟩
    exact diagonal_map v

def unit : Family (fun m n => PLift (m = n)) where
  cells _ := []
  inj := fun _ => Subsingleton.elim _ _
  action {m _} d := d.down ▸ (LinearMap.id : Vec m →ₗ[ℝ] Vec m)
  cost {m _} _ _ := 7*m+3
  code := Kernel.copy 5
  correct := by
    rintro m n ⟨rfl⟩
    exact identity m

def cellsEnc : ValueEncoding real Cells :=
  encList (.ofFixedLength (fun v => [v]) 1 (fun _ => rfl) (by intro a b h; simpa using h))

theorem cells_encode (l : Cells) : cellsEnc.encode l = .inl l.length :: l := by
  change .inl l.length :: l.flatMap (fun v => [v]) = _
  simp

end
end MatrixAlgorithms.Operator
