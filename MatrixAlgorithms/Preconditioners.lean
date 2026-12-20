import MatrixAlgorithms.PreconditionedWork
import Mathlib.Tactic.Ring

/-! Diagonal preconditioning, with a single assembled program across
sizes and runtime counts. Neither a positive diagonal nor convergence
is required for the time and value theorems. -/
namespace MatrixAlgorithms
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

namespace Operator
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

end Operator
namespace Preconditioned
open Operator

abbrev DenseInput := Input Dense.Mat Diag
abbrev SparseInput := Input Entries Diag

theorem dense_time (z : DenseInput) :
    budget rows diagonal z ≤ z.k*(9*z.n^2+42*z.n+34)+23 := by
  apply (envelope rows diagonal z (z.n*(9*z.n+11)+7) (10*z.n+4)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl)).trans
  exact le_of_eq (by ring)

theorem sparse_time (z : SparseInput) :
    budget triples diagonal z ≤ z.k*(35*z.n+16*z.a.1+42)+23 := by
  apply (envelope triples diagonal z (4*z.n+16*z.a.1+15) (10*z.n+4)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl)).trans
  exact le_of_eq (by ring)

variable (reuse : Bool)

theorem dense_room (z : DenseInput) :
    correction rows diagonal reuse z+z.n ≤ z.n^2+7*z.n+9 := by
  unfold correction residual image extent pre tail Request.limit Request.base Request.right
  change z.n+1+1+z.n+1+((encList vectorEnc).encode (Dense.rows z.a)).length+3+
    (vectorEnc.encode (List.ofFn z.d.values)).length+1+extra reuse z.n+z.n+z.n ≤ _
  rw [vector_length,Dense.rows_length,Nat.mul_add,Nat.mul_one,pow_two]
  unfold extra
  split <;> omega

theorem sparse_room (z : SparseInput) :
    correction triples diagonal reuse z+z.n ≤ 6*z.n+3*z.a.1+11 := by
  unfold correction residual image extent pre tail Request.limit Request.base Request.right
  change z.n+1+1+z.n+1+(COO.triplesEnc.encode z.a.2.triples).length+3+
    (vectorEnc.encode (List.ofFn z.d.values)).length+1+extra reuse z.n+z.n+z.n ≤ _
  rw [vector_length,COO.triples_length]
  unfold COO.height COO.weights COO.columns extra
  split <;> omega

/-- A uniform logarithmic word bound with no prescribed iteration schedule. -/
private theorem linear {F : Shape} (A : Family F) (size : Input F Diag → ℕ)
    (pc : (program A diagonal reuse).size < 2^8)
    (room : ∀ z, correction A diagonal reuse z+z.n ≤ 16*size z+15)
    (time : ∀ z, budget A diagonal z ≤ 42*size z) :
    UniformComputableInOLogWord (enc A diagonal) vectorEnc (solve A diagonal) size id := by
  apply UniformComputableInOLogWord.of_program (k := 8) (c := 42)
    ((program A diagonal reuse).program 0) (by decide) (by decide)
  intro z w hw fit
  obtain ⟨wide,enough⟩ := space_of_width hw
  obtain ⟨t,run,cost⟩ := solve_run A diagonal reuse z
    (pc.trans_le (Nat.pow_le_pow_right (by decide) wide)) ((room z).trans_lt enough) fit
  exact ⟨t,run,cost.trans (time z)⟩

theorem dense_bound :
    UniformComputableInOLogWord (enc rows diagonal) vectorEnc (solve rows diagonal)
      (fun z => (z.k+1)*(z.n^2+z.n+1)) id := by
  apply linear true rows _ (by decide)
  · intro z
    apply (dense_room true z).trans
    rw [Nat.succ_mul z.k]
    omega
  · intro z
    apply (dense_time z).trans
    have step : 9*z.n^2+42*z.n+34 ≤ 42*(z.n^2+z.n+1) := by omega
    apply (Nat.add_le_add_right (Nat.mul_le_mul_left z.k step) 23).trans
    rw [Nat.succ_mul z.k, Nat.mul_left_comm z.k 42]
    omega

theorem sparse_bound :
    UniformComputableInOLogWord (enc triples diagonal) vectorEnc (solve triples diagonal)
      (fun z => (z.k+1)*(z.n+z.a.1+1)) id := by
  apply linear true triples _ (by decide)
  · intro z
    apply (sparse_room true z).trans
    rw [Nat.succ_mul z.k]
    omega
  · intro z
    apply (sparse_time z).trans
    have step : 35*z.n+16*z.a.1+42 ≤ 42*(z.n+z.a.1+1) := by omega
    apply (Nat.add_le_add_right (Nat.mul_le_mul_left z.k step) 23).trans
    rw [Nat.succ_mul z.k, Nat.mul_left_comm z.k 42]
    omega

end Preconditioned
end
end MatrixAlgorithms
