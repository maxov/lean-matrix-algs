import Algorithms.Laplacian.Solve.Theory.SparseFactor

/-! Elimination with fixed vertex labels. The Schur complement pads the
removed vertex with a zero row and column. The factorization keeps its
diagonal pivot in that slot, separate from the remaining graph. -/
namespace GraphAlgorithms.Schur
noncomputable section
open MatrixAlgorithms (Vec)
open Matrix Finset MatrixAlgorithms.SparseFactor
abbrev Mat (n : ℕ) (K : Type := ℝ) := Matrix (Fin n) (Fin n) K
variable {n m : ℕ} {A : Mat n}

/-- Row sums are the weights of the edges to ground. -/
def shift (A : Mat n) (i : Fin n) := ∑ j, A i j

structure Network (A : Mat n) : Prop where
  symm : ∀ i j, A i j = A j i
  off : ∀ i j, i ≠ j → A i j ≤ 0
  ground : ∀ i, 0 ≤ shift A i

def Strict (A : Mat n) := ∀ i, 0 < shift A i

theorem system_shift (G : Graph n m) (d : Vec n) (i : Fin n) :
    shift (system G d) i = d i := by
  simp [shift, system, G.lap_eq, Matrix.sub_apply, diagonal_apply,
    sum_add_distrib, sum_sub_distrib, ← G.degree_eq]

theorem system_network (G : Graph n m) (d : Vec n) (hd : ∀ i, 0 ≤ d i) :
    Network (system G d) := by
  constructor
  · intro i j
    exact congrArg (fun M => M j i) (system_symm G d)
  · intro i j ne
    simpa [system, G.lap_eq, diagonal_apply, ne, Ne.symm ne] using G.adjacency_nonneg i j
  · intro i
    rw [system_shift]
    exact hd i

theorem system_strict (G : Graph n m) (d : Vec n) (hd : ∀ i, 0 < d i) :
    Strict (system G d) := fun i => by rw [system_shift]; exact hd i

theorem lap_network (G : Graph n m) : Network G.lap := by
  simpa [system] using system_network G (fun _ => 0) (fun _ => le_rfl)

theorem lap_shift (G : Graph n m) (i : Fin n) : shift G.lap i = 0 := by
  simpa [system] using system_shift G (fun _ => 0) i

/-- Conductance in the graph represented by a matrix, ignoring loops. -/
def weight (A : Mat n) (i j : Fin n) : ℝ := if i = j then 0 else -A i j

theorem Network.weight_nonneg (h : Network A) (i j : Fin n) : 0 ≤ weight A i j := by
  by_cases eq : i = j
  · simp [weight,eq]
  · simpa [weight,eq] using h.off i j eq

theorem weight_sum (A : Mat n) (i : Fin n) :
    (∑ j, weight A i j) = A i i - shift A i := by
  have eq (j : Fin n) : weight A i j = (if i = j then A i i else 0) - A i j := by
    by_cases e : i = j <;> simp [weight,e]
  simp [eq,sum_sub_distrib,shift]

theorem Network.diag_le (h : Network A) (i : Fin n) : shift A i ≤ A i i := by
  rw [← sub_nonneg, ← weight_sum]
  exact sum_nonneg fun j _ => h.weight_nonneg i j

theorem Network.diag (h : Network A) (i : Fin n) : 0 ≤ A i i :=
  (h.ground i).trans (h.diag_le i)

/-- A zero pivot in this class can only be an isolated vertex. -/
theorem Network.zero_row (h : Network A) {k : Fin n} (hz : A k k = 0) (i : Fin n) :
    A k i = 0 := by
  by_cases eq : k = i
  · rwa [← eq]
  have le := single_le_sum (f := weight A k) (fun j _ => h.weight_nonneg k j) (mem_univ i)
  rw [weight_sum, hz, weight, ite_eq_right eq] at le
  linarith [h.off k i eq, h.ground k]

def schur {K : Type} [Field K] (A : Mat n K) (k : Fin n) : Mat n K :=
  Matrix.of fun i j => A i j - A i k / A k k * A k j

def separate {K : Type} [Field K] (A : Mat n K) (k : Fin n) : Mat n K :=
  Matrix.of fun i j => if i = k then (if j = k then A k k else 0) else schur A k i j

theorem schur_symm (h : Network A) (k i j : Fin n) :
    schur A k i j = schur A k j i := by
  simp only [schur, of_apply]
  rw [h.symm i j, h.symm i k, h.symm j k]
  ring

theorem schur_zero (h : Network A) (k j : Fin n) : schur A k k j = 0 := by
  simp only [schur, of_apply]
  by_cases hz : A k k = 0
  · rw [h.zero_row hz j]; ring
  · rw [div_self hz]; ring

theorem schur_shift (A : Mat n) (k i : Fin n) :
    shift (schur A k) i = shift A i - A i k / A k k * shift A k := by
  simp [shift, schur, sum_sub_distrib, mul_sum]

theorem shift_le (h : Network A) {k i : Fin n} (ne : i ≠ k) :
    shift A i ≤ shift (schur A k) i := by
  rw [schur_shift]
  have := mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (h.off _ _ ne) (h.diag k)) (h.ground k)
  linarith

theorem schur_network (h : Network A) (k : Fin n) : Network (schur A k) := by
  refine ⟨schur_symm h k, ?_, ?_⟩
  · intro i j ne
    by_cases a : i = k
    · rw [a, schur_zero h]
    by_cases b : k = j
    · rw [← b, schur_symm h, schur_zero h]
    exact sub_nonpos.mpr ((h.off _ _ ne).trans (mul_nonneg_of_nonpos_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (h.off _ _ a) (h.diag k)) (h.off _ _ b)))
  intro i
  by_cases a : i = k
  · simp [a,shift,schur_zero h]
  exact (h.ground i).trans (shift_le h a)

/-- A graph Laplacian stays a graph Laplacian, even at a zero pivot. -/
theorem schur_laplacian (G : Graph n m) (k : Fin n) :
    Network (schur G.lap k) ∧ ∀ i, shift (schur G.lap k) i = 0 :=
  ⟨schur_network (lap_network G) k, fun i => by simp [schur_shift, lap_shift]⟩

/-- Exact fill between surviving vertices, in addition to any edge already there. -/
theorem fill (A : Mat n) {k i j : Fin n} (hi : i ≠ k) (hj : k ≠ j) (ne : i ≠ j) :
    weight (schur A k) i j = weight A i j + weight A i k * weight A k j / A k k := by
  simp only [weight, ite_eq_right ne, ite_eq_right hi, ite_eq_right hj, schur, of_apply]
  ring

theorem separate_shift (A : Mat n) (k i : Fin n) :
    shift (separate A k) i = if i = k then A k k else shift (schur A k) i := by
  by_cases eq : i = k <;> simp [shift,separate,eq]

theorem separate_network (h : Network A) (k : Fin n) : Network (separate A k) := by
  have g := schur_network h k
  constructor
  · intro i j
    by_cases a : i = k <;> by_cases b : j = k <;>
      simp [separate,a,b, show ∀ i, schur A k i k = 0 from
        fun i => (g.symm i k).trans (schur_zero h _ _), g.symm i j]
  · intro i j ne
    by_cases a : i = k
    · subst i
      simp [separate,Ne.symm ne]
    simpa [separate,a] using g.off i j ne
  intro i
  rw [separate_shift]
  split
  · exact h.diag k
  · exact g.ground i

theorem separate_strict (h : Network A) (pos : Strict A) (k : Fin n) :
    Strict (separate A k) := by
  intro i
  rw [separate_shift]
  split
  · exact (pos k).trans_le (h.diag_le k)
  · exact (pos i).trans_le (shift_le h ‹_›)

end
end GraphAlgorithms.Schur
