import GraphAlgorithms.Banked.Pivot
import GraphAlgorithms.Banked.FactorPass

/-! Exact elimination in any vertex order. The symmetric congruence is
valid for every prefix and for singular systems. Strictly positive shifts
ensure that the unmodified pivots form a positive diagonal. -/
namespace RealRAM.Schur
noncomputable section
open Matrix Finset MatrixAlgorithms.SparseFactor
variable {n m : ℕ} {A : Mat n}

/-- A prefix produces a list of elementary edits and an updated matrix.
Pivot entries stay at their original coordinates. -/
structure State (n : ℕ) where
  mat : Mat n
  ops : List (Edit n)

def advance (s : State n) (k : Fin n) : State n :=
  ⟨separate s.mat k, s.ops ++ edits s.mat k⟩

def build (A : Mat n) (order : List (Fin n)) : State n :=
  order.foldl advance ⟨A,[]⟩

def Complete (order : List (Fin n)) : Prop := ∀ i, i ∈ order

theorem build_append (A : Mat n) (l : List (Fin n)) (k : Fin n) :
    build A (l ++ [k]) = advance (build A l) k := by simp [build]

theorem build_network (h : Network A) (l : List (Fin n)) : Network (build A l).mat := by
  induction l using List.reverseRecOn with
  | nil => exact h
  | append_singleton l k ih =>
    rw [build_append]
    exact separate_network ih k

theorem build_strict (h : Network A) (pos : Strict A) (l : List (Fin n)) :
    Strict (build A l).mat := by
  induction l using List.reverseRecOn with
  | nil => exact pos
  | append_singleton l k ih =>
    rw [build_append]
    exact separate_strict (build_network h l) ih k

theorem length_bound (A : Mat n) (l : List (Fin n)) : (build A l).ops.length ≤ l.length * n := by
  induction l using List.reverseRecOn with
  | nil => simp [build]
  | append_singleton l k ih =>
    have le : (edits (build A l).mat k).length ≤ n := by
      simpa [edits] using List.length_filterMap_le (record (build A l).mat k) (List.finRange n)
    rw [build_append]
    simpa [advance, Nat.succ_mul] using Nat.add_le_add ih le

/-- Previously eliminated rows stay isolated, even across repeated pivots. -/
theorem isolated (A : Mat n) (l : List (Fin n)) {i : Fin n} (hi : i ∈ l)
    (j : Fin n) (ne : i ≠ j) : (build A l).mat i j = 0 := by
  induction l using List.reverseRecOn generalizing j with
  | nil => simp at hi
  | append_singleton l k ih =>
    rw [build_append]
    by_cases e : i = k
    · simp [advance,separate, e, show j ≠ k by exact Ne.symm (e ▸ ne)]
    have mem : i ∈ l := by simpa [e] using hi
    simp [advance,separate,e,schur,ih mem j ne,ih mem k e]

def pivots (s : State n) : Vec n := fun i => s.mat i i

theorem diagonalized (A : Mat n) {l : List (Fin n)} (done : Complete l) :
    (build A l).mat = diagonal (pivots (build A l)) := by
  ext i j
  by_cases e : i = j
  · subst j; simp [pivots]
  simp [e,isolated A l (done i) j e]

theorem run_append (l r : List (Edit n)) (x : Vec n) :
    MatrixAlgorithms.SparseFactor.run (l ++ r) x = MatrixAlgorithms.SparseFactor.run r (MatrixAlgorithms.SparseFactor.run l x) := by simp [MatrixAlgorithms.SparseFactor.run]

/-- The invariant B A Bᵀ = M before and after each pivot. -/
theorem congruence (h : Network A) (l : List (Fin n)) (x : Vec n) :
    MatrixAlgorithms.SparseFactor.run (build A l).ops (A *ᵥ MatrixAlgorithms.SparseFactor.run (transposed (build A l).ops) x) =
      (build A l).mat *ᵥ x := by
  induction l using List.reverseRecOn generalizing x with
  | nil => rfl
  | append_singleton l k ih =>
    rw [build_append]
    have tr (a b : List (Edit n)) :
        transposed (a ++ b) = transposed b ++ transposed a := by simp [transposed]
    simp only [advance, tr, run_append, ih, pivot_spec (build_network h l)]

theorem run_injective (ops : List (Edit n)) : Function.Injective (MatrixAlgorithms.SparseFactor.run ops) := by
  intro x y eq
  apply dotProduct_eq
  intro u
  obtain ⟨v,rfl⟩ := onto (transposed ops) u
  rw [← adjoint, ← adjoint, eq]

def answer (s : State n) (b : Vec n) :=
  MatrixAlgorithms.SparseFactor.run (transposed s.ops) (divide (pivots s) (MatrixAlgorithms.SparseFactor.run s.ops b))

/-- For singular Laplacians the transformed demand must vanish at every
zero pivot. -/
theorem solve_iff (h : Network A) {l : List (Fin n)} (done : Complete l) (b : Vec n) :
    A *ᵥ answer (build A l) b = b ↔
      ∀ i, pivots (build A l) i = 0 → MatrixAlgorithms.SparseFactor.run (build A l).ops b i = 0 := by
  rw [← (run_injective (build A l).ops).eq_iff, answer, congruence h, diagonalized A done]
  constructor
  · intro eq i z
    have at_i := congrFun eq i
    rw [mulVec_diagonal,z,zero_mul] at at_i
    exact at_i.symm
  intro compat
  funext i
  rw [mulVec_diagonal,divide]
  by_cases hz : pivots (build A l) i = 0
  · rw [hz,zero_mul,compat i hz]
  field_simp

theorem solve_consistent (h : Network A) {l : List (Fin n)} (done : Complete l)
    {b : Vec n} (consistent : ∃ z, A *ᵥ z = b) : A *ᵥ answer (build A l) b = b := by
  obtain ⟨z,rfl⟩ := consistent
  obtain ⟨u,rfl⟩ := onto (transposed (build A l).ops) z
  apply (solve_iff h done _).mpr
  intro i hz
  rw [congruence h, diagonalized A done, mulVec_diagonal,hz,zero_mul]

theorem lap_solve (G : Graph n m) {l : List (Fin n)} (done : Complete l)
    {b : Vec n} (consistent : ∃ z, G.lap *ᵥ z = b) :
    G.lap *ᵥ answer (build G.lap l) b = b :=
  solve_consistent (lap_network G) done consistent

theorem positive (h : Network A) (pos : Strict A) (l : List (Fin n)) (i : Fin n) :
    0 < pivots (build A l) i :=
  (build_strict h pos l i).trans_le ((build_network h l).diag_le i)

def factor (h : Network A) (pos : Strict A) (l : List (Fin n)) : Factor n :=
  ⟨(build A l).ops, pivots (build A l), positive h pos l⟩

theorem exact_factor (h : Network A) (pos : Strict A) {l : List (Fin n)}
    (done : Complete l) (x : Vec n) :
    quad A (MatrixAlgorithms.SparseFactor.run (transposed (factor h pos l).ops) x) =
      diagEnergy (factor h pos l).pivot x := by
  simp only [factor,quad]
  rw [dotProduct_comm, ← adjoint, congruence h, diagonalized A done]
  apply sum_congr rfl
  intro i _
  rw [mulVec_diagonal]
  ring

theorem good (h : Network A) (pos : Strict A) {l : List (Fin n)} (done : Complete l) :
    Good (factor h pos l) A := by
  intro x
  rw [exact_factor h pos done]
  have nn : 0 ≤ diagEnergy (factor h pos l).pivot x :=
    sum_nonneg fun i _ => mul_nonneg ((factor h pos l).pos i).le (sq_nonneg _)
  exact ⟨le_rfl, by linarith⟩

theorem solve (h : Network A) (pos : Strict A) {l : List (Fin n)} (done : Complete l)
    (b : Vec n) : A *ᵥ correct (factor h pos l) b = b :=
  (solve_iff h done b).mpr fun i z => False.elim ((positive h pos l i).ne' z)

/-- Query cost only. The stored factor can be reused for every RHS. -/
theorem query (h : Network A) (pos : Strict A) {l : List (Fin n)} (done : Complete l)
    (b : Vec n) :
    Hoare correction (fun s => s.nat 0 0 = n ∧ Stored (factor h pos l) s ∧ Holds 7 b s)
      (fun t => Stored (factor h pos l) t ∧ ∃ y, Holds 7 y t ∧ A *ᵥ y = b)
      (9 + 10*n + 50*(build A l).ops.length) := by
  apply liftHoare
  rintro s ⟨hn,stored,hb⟩
  apply (correction_spec stored hn hb).weaken (fun _ => id) _
  · simp only [factor,correctionTime]
    omega
  rintro t ⟨f,y⟩
  exact ⟨stored.keep f (by decide) (by decide),_,y,solve h pos done b⟩

end
end RealRAM.Schur
