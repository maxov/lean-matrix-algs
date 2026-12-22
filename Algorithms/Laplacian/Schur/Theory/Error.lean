import Algorithms.Laplacian.Schur.Theory.ExactFactor

/-! Deterministic error accounting for approximate elimination. At each
pivot the error is the sampled fill minus the exact fill, supported on
the remaining vertices. The final error is their ordinary sum. -/
namespace GraphAlgorithms.Schur
noncomputable section
open MatrixAlgorithms (Vec)
open Matrix Finset MatrixAlgorithms.SparseFactor
variable {n m : ℕ} {A D E : Mat n} {s : State n} {l : List (Fin n)}

/-- An update does not touch the row or column of an eliminated vertex. -/
def Away (D : Mat n) (k : Fin n) := ∀ i, D k i = 0 ∧ D i k = 0

/-- The pivot history is stored newest first. Each step may perturb the
active submatrix arbitrarily, provided the next pivot has a valid network.
No independence or bounds on the errors are needed for this identity. -/
inductive Trace (A : Mat n) : List (Fin n) → State n → Mat n → Prop
  | start : Trace A [] ⟨A, []⟩ 0
  | step {l : List (Fin n)} {s : State n} {E : Mat n} (prev : Trace A l s E)
      (h : Network s.mat) (k : Fin n) (D : Mat n) (loc : ∀ i ∈ k :: l, Away D i) :
      Trace A (k :: l) ⟨separate s.mat k + D, s.ops ++ edits s.mat k⟩ (E + D)

theorem build_trace (h : Network A) (order : List (Fin n)) :
    Trace A order.reverse (build A order) 0 := by
  induction order using List.reverseRecOn with
  | nil => exact Trace.start
  | append_singleton order k ih =>
    rw [build_append]
    simpa [advance] using ih.step (build_network h order) k 0 (by simp [Away])

private theorem transpose_append (a b : List (Edit n)) (x : Vec n) :
    MatrixAlgorithms.SparseFactor.run (transposed (a ++ b)) x = MatrixAlgorithms.SparseFactor.run (transposed a) (MatrixAlgorithms.SparseFactor.run (transposed b) x) := by
  rw [show transposed (a ++ b) = transposed b ++ transposed a by simp [transposed],run_append]

private theorem fixed_step (A : Mat n) {k : Fin n} (loc : Away D k) (x : Vec n) :
    quad D (MatrixAlgorithms.SparseFactor.run (transposed (edits A k)) x) = quad D x := by
  have cols (i : Fin n) : MatrixAlgorithms.SparseFactor.run (edits A k) (D i) = D i := by
    funext j
    rw [run_edits,(loc i).2,mul_zero,add_zero]
  have right : D *ᵥ MatrixAlgorithms.SparseFactor.run (transposed (edits A k)) x = D *ᵥ x := by
    funext i
    change dotProduct (D i) _ = _
    rw [← adjoint,cols]
    rfl
  have zero : (D *ᵥ x) k = 0 := by
    simp [mulVec,dotProduct,fun i => (loc i).1]
  have left : MatrixAlgorithms.SparseFactor.run (edits A k) (D *ᵥ x) = D *ᵥ x := by
    funext i
    rw [run_edits,zero,mul_zero,add_zero]
  rw [quad,right,dotProduct_comm,← adjoint,left,dotProduct_comm]
  rfl

theorem Trace.fixed (tr : Trace A l s E) (loc : ∀ i ∈ l, Away D i) (x : Vec n) :
    quad D (MatrixAlgorithms.SparseFactor.run (transposed s.ops) x) = quad D x := by
  induction tr generalizing x with
  | start => rfl
  | step prev h k M support ih =>
    simp only [transpose_append]
    rw [ih (fun i hi => loc i (List.mem_cons_of_mem _ hi)), fixed_step _ (loc k (by simp))]

private theorem quad_add (A D : Mat n) (x : Vec n) :
    quad (A + D) x = quad A x + quad D x := by rw [quad,add_mulVec,dotProduct_add]; rfl

/-- In the original coordinates, all local errors add with coefficient one. -/
theorem Trace.energy (tr : Trace A l s E) (x : Vec n) :
    quad (A + E) (MatrixAlgorithms.SparseFactor.run (transposed s.ops) x) = quad s.mat x := by
  induction tr generalizing x with
  | start => rw [add_zero]; rfl
  | step prev h k M loc ih =>
    simp only [transpose_append,← add_assoc,quad_add]
    rw [prev.fixed (fun i hi => loc i (List.mem_cons_of_mem _ hi)), fixed_step _ (loc k (by simp))]
    rw [← quad_add, ih]
    congr 1
    rw [quad,dotProduct_comm,← adjoint,pivot_spec h,dotProduct_comm]
    rfl

theorem Trace.isolated (tr : Trace A l s E) {i : Fin n} (hi : i ∈ l)
    (j : Fin n) (ne : i ≠ j) : s.mat i j = 0 := by
  induction tr generalizing j with
  | start => simp at hi
  | step prev h k M loc ih =>
    simp only [Matrix.add_apply,(loc i hi j).1,add_zero]
    by_cases e : i = k
    · subst i
      simp [separate,Ne.symm ne]
    have mem := (List.mem_cons.mp hi).resolve_left e
    simp [separate,e,schur,ih mem j ne,ih mem k e]

theorem Trace.diagonalized (tr : Trace A l s E) (done : Complete l) :
    s.mat = diagonal (pivots s) := by
  ext i j
  by_cases eq : i = j
  · subst j; simp [pivots]
  simp [eq,tr.isolated (done i) j eq]

theorem Trace.factor_energy (tr : Trace A l s E) (done : Complete l) (x : Vec n) :
    quad (A + E) (MatrixAlgorithms.SparseFactor.run (transposed s.ops) x) = diagEnergy (pivots s) x := by
  rw [tr.energy,tr.diagonalized done,quad]
  apply sum_congr rfl
  intro i _
  rw [mulVec_diagonal]
  ring

/-- A single spectral event on the sum of local errors suffices. -/
def Small (A E : Mat n) := ∀ x, |quad E x| ≤ quad A x / 2

theorem Trace.positive {G : Graph n m} {d : Vec n} (tr : Trace (system G d) l s E)
    (done : Complete l) (small : Small (system G d) E) (hd : ∀ i, 0 < d i)
    (i : Fin n) : 0 < pivots s i := by
  let u : Vec n := Pi.single i 1
  let x := MatrixAlgorithms.SparseFactor.run (transposed s.ops) u
  have zero (ops : List (Edit n)) : MatrixAlgorithms.SparseFactor.run ops 0 = 0 := by
    induction ops with
    | nil => rfl
    | cons a ops ih =>
      change MatrixAlgorithms.SparseFactor.run ops (a.apply 0) = 0
      simpa [Edit.apply] using ih
  have ne : x ≠ 0 := by
    intro eq
    have hu := run_injective (transposed s.ops) (eq.trans (zero _).symm)
    simpa [u] using congrFun hu i
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  have pos : 0 < quad (system G d) x := by
    rw [system_energy]
    apply add_pos_of_pos_of_nonneg _ (G.energy_nonneg x)
    exact sum_pos' (fun k _ => mul_nonneg (hd k).le (sq_nonneg _))
      ⟨j,mem_univ j,mul_pos (hd j) (sq_pos_of_ne_zero hj)⟩
  have diag : diagEnergy (pivots s) u = pivots s i := by
    simp [diagEnergy,u,Pi.single_apply]
  have eq : quad (system G d + E) x = pivots s i := (tr.factor_energy done u).trans diag
  rw [quad_add] at eq
  linarith only [pos,eq,(abs_le.mp (small x)).1]

theorem Trace.good (tr : Trace A l s E) (done : Complete l) (small : Small A E)
    (pos : ∀ i, 0 < pivots s i) :
    Good (doubled ⟨s.ops,pivots s,pos⟩) A := by
  apply doubled_good
  intro x
  change quad A (MatrixAlgorithms.SparseFactor.run (transposed s.ops) x) / 2 ≤ diagEnergy (pivots s) x ∧
    diagEnergy (pivots s) x ≤ 3 * quad A (MatrixAlgorithms.SparseFactor.run (transposed s.ops) x) / 2
  rw [← tr.factor_energy done,quad_add]
  obtain ⟨lo,hi⟩ := abs_le.mp (small (MatrixAlgorithms.SparseFactor.run (transposed s.ops) x))
  constructor <;> linarith only [lo,hi]

/-- For the cut systems, the spectral event also ensures positive pivots. -/
theorem Trace.preconditioner {G : Graph n m} {d : Vec n} (tr : Trace (system G d) l s E)
    (done : Complete l) (small : Small (system G d) E) (hd : ∀ i, 0 < d i) :
    ∃ F : Factor n, F.ops = s.ops ∧ (∀ i, F.pivot i = 2 * pivots s i) ∧
      Good F (system G d) :=
  ⟨_,rfl,fun _ => rfl,tr.good done small (tr.positive done small hd)⟩

end
end GraphAlgorithms.Schur
