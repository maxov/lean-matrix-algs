import Algorithms.Solvers.Chebyshev.Accuracy
import Algorithms.Solvers.Chebyshev.Theory.Factor
import Algorithms.Solvers.Factorization.Work
import Algorithms.Solvers.Preconditioning.Diagonal

/-!
# Sparse preconditioned Chebyshev in logarithmic word width

The operator input is one coordinate list. A diagonal preconditioner
uses a single vector. A supplied factor uses one list of ordered edits
and a pivot vector, shared across all passes and both orientations.
-/
noncomputable section
namespace MatrixAlgorithms.Chebyshev.RAM.Problem
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib Operator
open SparseFactor (Raw family Compatible quad)
open scoped Matrix

abbrev Sparse := Problem Entries Diag
abbrev Factored := Problem Entries Raw

/-- Richardson with separate image and residual buffers needs three
scratch vectors. Chebyshev overwrites its image with the residual and
uses the freed vector for the displacement. -/
private theorem limit_eq {F G : Shape} (A : Family F) (B : Family G) (z : Problem F G) :
    limit A B z.raw = Preconditioned.correction A B false z.raw.problem + z.n := by
  change extent A B z.raw + 3*z.n = extent A B z.raw + z.n + z.n + z.n
  omega

theorem sparse_room (z : Sparse) : limit triples diagonal z.raw ≤ 6*z.n+3*z.a.1+11 := by
  rw [limit_eq]
  exact Preconditioned.sparse_room false z.raw.problem

theorem factored_room (z : Factored) :
    limit triples family z.raw ≤ 6*z.n+3*z.a.1+3*z.d.ops.length+14 := by
  rw [limit_eq]
  exact Preconditioned.factored_room false z.raw.problem

theorem sparse_time (z : Sparse) :
    budget triples diagonal z ≤
      4*z.n+43 + steps z.lower z.upper z.ε * (46*z.n+16*z.a.1+64) := by
  apply (envelope triples diagonal z (T := 4*z.n+16*z.a.1+15+(10*z.n+4))
    (fun _ _ => le_rfl)).trans
  exact le_of_eq (by ring)

theorem factored_time (z : Factored) :
    budget triples family z ≤ 4*z.n+43 +
      steps z.lower z.upper z.ε * (56*z.n+16*z.a.1+34*z.d.ops.length+90) := by
  apply (envelope triples family z (T := 4*z.n+16*z.a.1+15+(34*z.d.ops.length+20*z.n+30))
    (fun _ _ => le_rfl)).trans
  exact le_of_eq (by ring)

private theorem sparse_log {G : Shape} (B : Family G)
    (scale : Problem Entries G → ℕ) (pc : (program triples B).size < 2^8)
    (room : ∀ z, limit triples B z.raw ≤ 16*scale z+15)
    (time : ∀ z, budget triples B z ≤ 90*scale z +
      steps z.lower z.upper z.ε * (90*scale z)) :
    UniformComputableInOLogWord (encoding triples B) vectorEnc (answer triples B)
      (fun z => (steps z.lower z.upper z.ε + 1) * scale z) id := by
  apply UniformComputableInOLogWord.of_program (k := 8) (c := 90)
    ((program triples B).program 0) (by decide) (by decide)
  intro z w hw _
  obtain ⟨wide,enough⟩ := space_of_width hw
  have fit := (room z).trans_lt (show 16*scale z+15 < 2^w by
    rw [Nat.succ_mul (steps z.lower z.upper z.ε)] at enough; omega)
  obtain ⟨j,run,cost⟩ := (solve_run triples B z
    (pc.trans_le (Nat.pow_le_pow_right (by decide) wide)) fit).1
  exact ⟨j,run,cost.trans ((time z).trans (by simp only [id]; exact le_of_eq (by ring)))⟩

theorem sparse_bound :
    UniformComputableInOLogWord (encoding triples diagonal) vectorEnc (answer triples diagonal)
      (fun z => (steps z.lower z.upper z.ε + 1) * (z.n+z.a.1+1)) id := by
  refine sparse_log diagonal (fun z => z.n+z.a.1+1) (by decide) ?_ ?_
  · intro z; exact (sparse_room z).trans (by omega)
  intro z
  exact (sparse_time z).trans
    (Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega)))

theorem factored_bound :
    UniformComputableInOLogWord (encoding triples family) vectorEnc (answer triples family)
      (fun z => (steps z.lower z.upper z.ε + 1) * (z.n+z.a.1+z.d.ops.length+1)) id := by
  refine sparse_log family (fun z => z.n+z.a.1+z.d.ops.length+1) (by decide) ?_ ?_
  · intro z; exact (factored_room z).trans (by omega)
  intro z
  exact (factored_time z).trans
    (Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega)))

/-- A supplied factor with the standard compatibility interval. It may
have zero pivots. The tolerance is given as a field element. -/
def factored {n m : ℕ} (A : COO n n m) (ops : List (SparseFactor.Edit n)) (pivot b x : Vec n)
    {ε : ℝ} (he : 0 < ε) : Factored :=
  ⟨n,⟨m,A⟩,⟨rfl,ops,pivot⟩,x,b,1/3,1,ε,by norm_num,by norm_num,he⟩

/-- Actual execution for a compatible factor. The analysis may pick any
p with 2⁻ᵖ ≤ ε. No word representing p occurs in the input or program. -/
theorem factored_run {n m w p : ℕ} (A : COO n n m) {ops : List (SparseFactor.Edit n)}
    {pivot : Vec n} (b x : Vec n) {ε : ℝ} (he : 0 < ε) (precision : (1/2:ℝ)^p ≤ ε)
    (symm : A.matrixᵀ = A.matrix) (good : Compatible ops pivot A.matrix)
    (hw : Cslib.WordRAM.logWidth 8 (n+m+ops.length+1) ≤ w) :
    let z := factored A ops pivot b x he
    ∃ (v : Vec n) (j : ℕ), ExecutesSlice (M := real) w ((program triples family).program 0)
        (.initList (.inl 0) ((encoding triples family).encode z))
        (vectorEnc.encode (List.ofFn v)) j ∧
      j ≤ 4*n+43 + ((9*(p+1)+16)/17) * (56*n+16*m+34*ops.length+90) ∧
      (∀ fuel, Clock.Space w ((program triples family).program 0) fuel
        (.initList (.inl 0) ((encoding triples family).encode z))
        (64*n+16*m+34*ops.length+130)) ∧
      ∀ y, A.matrix *ᵥ y = b → Real.sqrt (quad A.matrix (v-y)) ≤
        ε * Real.sqrt (quad A.matrix (x-y)) := by
  intro z
  obtain ⟨wide,enough⟩ := space_of_width hw
  have room := (factored_room z).trans_lt (show 6*n+3*m+3*ops.length+14 < 2^w by omega)
  have label : (program triples family).size < 2^8 := by decide
  obtain ⟨⟨j,run,time⟩,safe⟩ := solve_run triples family z
    (label.trans_le (Nat.pow_le_pow_right (by decide) wide)) room
  let T := 4*n+16*m+15+(34*ops.length+20*n+30)
  have bound : ∀ i < z.count, cost triples family z.raw i ≤ T := fun _ _ => le_rfl
  have rounds : z.count ≤ (9*(p+1)+16)/17 := SparseFactor.stopIndex_factor he precision
  refine ⟨iterate triples family z.raw z.count,j,run,?_,?_,?_⟩
  · apply time.trans
    apply (charge_le triples family z.raw (setup := 4*n+40) (overhead := 43) bound).trans
    exact Nat.add_le_add le_rfl (Nat.mul_le_mul rounds
      (by change T+32*n+43+2 ≤ _; unfold T; omega))
  · have eq : peak z.n T = 64*n+16*m+34*ops.length+130 := by
      change peak n T = _
      unfold peak storage T
      omega
    rw [← eq]
    exact safe T bound
  intro y sy
  have eq (v : Vec n) : quad A.matrix v = energy A.matrix.mulVecLin v := dotProduct_comm _ _
  rw [eq,eq]
  exact (good.spectrum symm).stopped (by norm_num) (by norm_num) he x (y := y) sy

end MatrixAlgorithms.Chebyshev.RAM.Problem
