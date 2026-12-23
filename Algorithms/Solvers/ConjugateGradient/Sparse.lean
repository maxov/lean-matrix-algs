import Algorithms.Solvers.ConjugateGradient.Work
import Algorithms.Solvers.Preconditioning.Fit

/-!
# Exact sparse positive semidefinite solves

Supply a coordinate list and two vectors. The identity preconditioner has
empty storage but pays for a full copy at every step. Taking n iterations
gives an exact solve without any spectral interval or bound on condition.
-/
noncomputable section
namespace MatrixAlgorithms.ConjugateGradient.RAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Operator
open scoped Matrix

abbrev Sparse := Input Entries (fun m n => PLift (m = n))

variable {n m w : ℕ}

def sparse (A : COO n n m) (x b : Vec n) : Sparse := ⟨n,⟨m,A⟩,⟨rfl⟩,x,b,n⟩

theorem sparse_room (z : Sparse) :
    limit triples unit z = 5*z.n + 3*z.a.1 + 10 := by
  change z.n+1+1+z.n+1+(COO.triplesEnc.encode z.a.2.triples).length+3+
    0+1+z.n+z.n+z.n = _
  rw [COO.triples_length]
  unfold COO.height COO.weights COO.columns
  omega

private theorem sparse_pc (hw : 8 ≤ w) : (program triples unit).size < 2^w :=
  lt_of_lt_of_le (by decide : (program triples unit).size < 2^8)
    (Nat.pow_le_pow_right (by decide) hw)

private theorem sparse_cost (z : Sparse) (i : ℕ) :
    cost triples unit z i = 11*z.n + 16*z.a.1 + 18 := by
  change 7*z.n+3 + (4*z.n + 16*z.a.1 + 15) = _
  omega

theorem sparse_time (z : Sparse) :
    budget triples unit z ≤ 21*z.n+16*z.a.1+55 + z.k*(62*z.n+16*z.a.1+73) := by
  apply (envelope triples unit z (T := 11*z.n + 16*z.a.1 + 18)
    (fun i _ => (sparse_cost z i).le)).trans
  change 4*z.n+16*z.a.1+15 + 17*z.n+40 +
    z.k*(11*z.n+16*z.a.1+18+51*z.n+55) ≤ _
  exact le_of_eq (by ring)

theorem sparse_bound :
    UniformComputableInOLogWord (enc triples unit) vectorEnc (answer triples unit)
      (fun z => (z.k+1)*(z.n+z.a.1+1)) id := by
  apply UniformComputableInOLogWord.of_program (k := 8) (c := 73)
    ((program triples unit).program 0) (by decide) (by decide)
  intro z w hw fit
  obtain ⟨wide,enough⟩ := space_of_width hw
  have room : limit triples unit z < 2^w := by
    rw [sparse_room]
    rw [Nat.succ_mul z.k] at enough
    omega
  obtain ⟨j,run,time⟩ := (solve_run triples unit z (sparse_pc wide) room
    (count_fits triples unit z fit)).1
  refine ⟨j,run,time.trans ((sparse_time z).trans ?_)⟩
  have h := Nat.mul_le_mul_left z.k (by omega :
    62*z.n+16*z.a.1+73 ≤ 73*(z.n+z.a.1+1))
  simp only [id,Nat.succ_mul z.k]
  rw [Nat.mul_add 73, Nat.mul_left_comm 73 z.k]
  omega

/-- The run always completes and the answer solves every consistent
symmetric positive semidefinite system. Repeated indices and empty arrays
are allowed. All word validity and scratch bounds follow from n and m. -/
theorem sparse_exact (A : COO n n m) (x b : Vec n)
    (hw : Cslib.WordRAM.logWidth 8 (n+m+1) ≤ w) :
    let z := sparse A x b
    InputFits w ((enc triples unit).encode z) ∧
    ∃ (v : Vec n) (j : ℕ), ExecutesSlice (M := real) w ((program triples unit).program 0)
      (.initList (.inl 0) ((enc triples unit).encode z)) (vectorEnc.encode (List.ofFn v)) j ∧
      j ≤ 21*n+16*m+55 + n*(62*n+16*m+73) ∧
      (∀ fuel, Clock.Space w ((program triples unit).program 0) fuel
        (.initList (.inl 0) ((enc triples unit).encode z)) (87*n+32*m+125)) ∧
      (A.matrixᵀ = A.matrix → (∀ y, 0 ≤ dotProduct (A.matrix *ᵥ y) y) →
        (∃ y, A.matrix *ᵥ y = b) → A.matrix *ᵥ v = b) := by
  let z := sparse A x b
  obtain ⟨wide,enough⟩ := space_of_width hw
  have fit : n < 2^w := by omega
  have room : limit triples unit z < 2^w := by
    rw [sparse_room]
    change 5*n+3*m+10 < _
    omega
  obtain ⟨⟨j,run,time⟩,mem⟩ := solve_run triples unit z (sparse_pc wide) room fit
  refine ⟨?_,(current triples unit z n).x,j,run,time.trans (sparse_time z),?_,?_⟩
  · refine Preconditioned.input_fits triples.toStorage unit.toStorage (z.request 0)
      ?_ fit (Workspace.triples_valid A fit fit (by omega)) ?_
    · change _ + 1 + n + n + n < 2^w at room
      omega
    · simp [unit, Record.Valid]
  · have eq : peak triples z (11*z.n+16*z.a.1+18) = 87*n+32*m+125 := by
      change 4*n+16*m+15+17*n+37 + (4*n+(11*n+16*m+18+51*n+53+2)) = _
      omega
    rw [← eq]
    exact mem _ fun i _ => (sparse_cost z i).le
  rintro symm pos ⟨y,sol⟩
  have swap (u v : Vec n) : dotProduct (A.matrix *ᵥ u) v = dotProduct (A.matrix *ᵥ v) u := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, symm]
  exact exact_solution (identity_admissible A.matrix.mulVecLin swap pos) (z := y) sol x le_rfl

end MatrixAlgorithms.ConjugateGradient.RAM
