import Algorithms.Laplacian.Schur.Theory.Graph
import Algorithms.Laplacian.Schur.Theory.Rational

/-!
# Dropping small edges supported by retained spokes

Fix one anchor. Each other vertex has at most n−2 non-spoke neighbors.
Omit a pair only when its aggregate conductance is at most 1/(2(n−2))
of both incident spokes. Restore the row sums by updating the diagonal.
The two-edge path through the anchor then pays for every omitted edge.
The factor two is attained on a triangle with unit spokes and a single
omitted edge of conductance 1/2.

The input matrix already coalesces all parallel records. Applying this
test separately to parallel edges would not give the same bound.
-/
namespace GraphAlgorithms.Schur.Spokes
open Matrix MatrixAlgorithms.SparseFactor MatrixAlgorithms.Chebyshev Finset
open MatrixAlgorithms (Vec)
variable {n : ℕ} {K : Type} [Field K] [LinearOrder K]

def denominator (n : ℕ) := 2 * max 1 (n-2)

def omitted (A : Mat n K) (r i j : Fin n) : K :=
  if i = j ∨ i = r ∨ j = r then 0 else
  if denominator n * (-A i j) ≤ min (-A i r) (-A j r) then -A i j else 0

def trim (A : Mat n K) (r : Fin n) : Mat n K :=
  Matrix.of fun i j => A i j + omitted A r i j -
    if i = j then ∑ a, omitted A r i a else 0

theorem real_trim (A : Mat n ℚ) (r : Fin n) :
    Rational.real (trim A r) = trim (Rational.real A) r := by
  ext i j
  simp [Rational.real,trim,omitted,apply_ite (fun a : ℚ => (a:ℝ))]
  norm_cast

variable {A : Mat n} (r : Fin n)

private theorem unchanged : shift (trim A r) = shift A := by
  funext i
  simp [trim,shift,sum_sub_distrib,sum_add_distrib]

private theorem weight_trim (i j : Fin n) :
    Schur.weight (trim A r) i j = Schur.weight A i j - omitted A r i j := by
  by_cases e : i = j
  · simp [Schur.weight,e,omitted]
  simp [Schur.weight,e,trim,sub_eq_add_neg,add_comm]

variable (h : Network A)
include h

private theorem symm (i j : Fin n) : omitted A r i j = omitted A r j i := by
  simp only [omitted, h.symm i j, min_comm (-A i r),or_comm (a := i = r),eq_comm (a := i) (b := j)]

private theorem range (i j : Fin n) :
    0 ≤ omitted A r i j ∧ omitted A r i j ≤ Schur.weight A i j := by
  unfold omitted
  split
  · exact ⟨le_rfl,h.weight_nonneg _ _⟩
  next ne =>
    have diff := (not_or.mp ne).1
    split
    · simp [Schur.weight,diff,h.off i j diff]
    exact ⟨le_rfl,h.weight_nonneg _ _⟩

theorem network : Network (trim A r) := by
  constructor
  · intro i j
    by_cases e : i = j
    · rw [e]
    simp [trim,e,Ne.symm e,h.symm i j,symm r h i j]
  · intro i j ne
    have le := (range r h i j).2
    simp only [trim,of_apply,Schur.weight,ite_eq_right ne] at le ⊢
    linarith
  rw [unchanged]
  exact h.ground


private theorem single (i j : Fin n) :
    (denominator n : ℝ) * omitted A r i j ≤ Schur.weight A i r := by
  unfold omitted
  split
  · simpa using h.weight_nonneg i r
  next ne =>
    have diff := (not_or.mp (not_or.mp ne).2).1
    split
    · next le => simpa [Schur.weight,diff] using (le_min_iff.mp le).1
    simpa using h.weight_nonneg i r

/-- The aggregate deleted weight at each vertex is at most half the
weight of its retained spoke. -/
theorem row (i : Fin n) : 2 * (∑ j, omitted A r i j) ≤ Schur.weight A i r := by
  by_cases eq : i = r
  · simp [eq,omitted,Schur.weight]
  let s := (univ.erase r).erase i
  have card : s.card = n-2 := by
    simp [s,card_erase_of_mem,eq,Nat.sub_sub]
  have add : ∑ j ∈ s, omitted A r i j = ∑ j, omitted A r i j := by
    have ii : omitted A r i i = 0 := by simp [omitted]
    have ir : omitted A r i r = 0 := by simp [omitted]
    have h₁ := sum_erase_add (univ.erase r) (omitted A r i) (show i ∈ univ.erase r by simp [eq])
    have h₂ := sum_erase_add univ (omitted A r i) (mem_univ r)
    rw [ii,add_zero] at h₁
    rw [ir,add_zero] at h₂
    exact h₁.trans h₂
  have many := sum_le_sum (s := s) (fun j _ => single r h i j)
  rw [← mul_sum,add,sum_const,nsmul_eq_mul,card] at many
  let d : ℝ := (max 1 (n-2) : ℕ)
  have pos : 0 < d := by unfold d; positivity
  have bound : ((n-2 : ℕ) : ℝ) ≤ d := Nat.cast_le.mpr (le_max_right ..)
  apply le_of_mul_le_mul_left _ pos
  rw [← mul_assoc, mul_comm d 2]
  unfold denominator at many
  rw [Nat.cast_mul,Nat.cast_ofNat] at many
  exact many.trans (mul_le_mul_of_nonneg_right bound (h.weight_nonneg i r))

private noncomputable def cost (W : Fin n → Fin n → ℝ) (x : Vec n) :=
  ∑ i, ∑ j, W i j / 2 * (x i - x j)^2

omit h in
private theorem cost_nonneg {W : Fin n → Fin n → ℝ} (nn : ∀ i j, 0 ≤ W i j) (x : Vec n) :
    0 ≤ cost W x :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (div_nonneg (nn i j) (by norm_num)) (sq_nonneg _)

private theorem energy_decomposition (x : Vec n) :
    energy A.mulVecLin x = diagEnergy (shift A) x + cost (Schur.weight A) x := by
  have eq := system_energy (graph h) (shift A) x
  rw [reconstruct,quad,dotProduct_comm,Graph.energy_eq,← (pairs n).symm.sum_comp,
    Fintype.sum_prod_type] at eq
  simpa [energy,cost,graph] using eq


private theorem spokes (x : Vec n) :
    (∑ i, Schur.weight A i r * (x i - x r)^2) ≤ cost (Schur.weight A) x := by
  let f := fun i j => Schur.weight A i j / 2 * (x i - x j)^2
  have nn (i j) : 0 ≤ f i j :=
    mul_nonneg (div_nonneg (h.weight_nonneg i j) (by norm_num)) (sq_nonneg _)
  have sym (i j) : f i j = f j i := by
    simp only [f,Schur.weight,h.symm i j,eq_comm (a := i) (b := j),sub_sq_comm (x i)]
  have split : (∑ i, Schur.weight A i r * (x i - x r)^2) =
      (∑ i ∈ univ.erase r, f i r) + ∑ j, f r j := by
    have single : (∑ i ∈ univ.erase r, f i r) = ∑ i, f i r := by
      simp [f]
    rw [single,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sym r i]
    unfold f
    ring
  rw [split]
  change _ ≤ ∑ i, ∑ j, f i j
  rw [← sum_erase_add univ (fun i => ∑ j, f i j) (mem_univ r)]
  exact add_le_add (sum_le_sum fun i _ => single_le_sum (fun j _ => nn i j) (mem_univ r)) le_rfl

private theorem loss (x : Vec n) :
    cost (omitted A r) x ≤ ∑ i, Schur.weight A i r * (x i - x r)^2 := by
  let f := fun i j => omitted A r i j * (x i - x r)^2
  have per (i j) : omitted A r i j / 2 * (x i - x j)^2 ≤ f i j + f j i := by
    unfold f
    rw [symm r h j i]
    linarith only [mul_nonneg (range r h i j).1 (sq_nonneg (x i + x j - 2*x r))]
  have eq : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := sum_comm
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => per i j).trans ?_
  simp only [sum_add_distrib,eq,← two_mul,mul_sum]
  refine sum_le_sum fun i _ => ?_
  simpa only [f,mul_assoc,mul_sum,sum_mul] using
    mul_le_mul_of_nonneg_right (row r h i) (sq_nonneg (x i - x r))


/-- A two-sided spectral comparison before any elimination. Ground
conductances and all spokes are retained unchanged. -/
theorem compare (x : Vec n) :
    energy (trim A r).mulVecLin x ≤ energy A.mulVecLin x ∧
    energy A.mulVecLin x ≤ 2 * energy (trim A r).mulVecLin x := by
  have kept := network r h
  have identity : cost (Schur.weight (trim A r)) x =
      cost (Schur.weight A) x - cost (omitted A r) x := by
    simp only [cost,weight_trim,sub_div,sub_mul,sum_sub_distrib]
  have paid : cost (omitted A r) x ≤ cost (Schur.weight (trim A r)) x := by
    apply (loss r h x).trans
    simpa only [weight_trim,show ∀ i, omitted A r i r = 0 by intro; simp [omitted],
      sub_zero] using spokes r kept x
  have nn := cost_nonneg (W := omitted A r) (fun i j => (range r h i j).1) x
  have shifts : 0 ≤ diagEnergy (shift A) x :=
    sum_nonneg fun i _ => mul_nonneg (h.ground i) (sq_nonneg _)
  rw [energy_decomposition h,energy_decomposition kept,unchanged]
  constructor <;> linarith only [identity,nn,paid,shifts]

end GraphAlgorithms.Schur.Spokes
