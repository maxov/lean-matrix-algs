import Algorithms.Laplacian.Schur.Theory.ExactFactor
import Algorithms.Solvers.Factorization.Theory.Action
import Algorithms.Solvers.Chebyshev.Theory.Recursive

/-!
# Recursive preconditioners from partial elimination

After an arbitrary prefix of pivots, pass only the surviving coordinates
to a smaller solver. Divide on the eliminated coordinates and undo the
congruence. For an inner spectral interval containing one, neither
operation worsens the interval, even if some pivots vanish.
-/
noncomputable section
namespace GraphAlgorithms.Schur.Partial
open Matrix Finset MatrixAlgorithms.SparseFactor
open MatrixAlgorithms (Vec)
open MatrixAlgorithms.Chebyshev (Spectrum inverseAction stopIndex energy)

variable {n k : ℕ} (A : Mat n) (l : List (Fin n))
  (e : Fin k ≃ {i : Fin n // i ∉ l}) (B : Vec k →ₗ[ℝ] Vec k)

/-- A genuine k by k operator. The numbering of surviving vertices is free. -/
def reduced : Mat k := (build A l).mat.submatrix (fun i => e i) (fun i => e i)

def gather : Vec n →ₗ[ℝ] Vec k where
  toFun x i := x (e i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Merge the exact pivot corrections with the smaller solver's output. -/
def scatter (x : Vec n) (y : Vec k) : Vec n :=
  fun i => if hi : i ∈ l then x i / (build A l).mat i i else y (e.symm ⟨i,hi⟩)

def block : Vec n →ₗ[ℝ] Vec n where
  toFun x := scatter A l e x (B (gather l e x))
  map_add' x y := by
    funext i
    by_cases hi : i ∈ l <;> simp [scatter, hi, add_div]
  map_smul' a x := by
    funext i
    by_cases hi : i ∈ l <;> simp [scatter, hi, mul_div_assoc]

/-- An operator on the original coordinates, using a solver on k survivors. -/
def lift : Vec n →ₗ[ℝ] Vec n :=
  let ops := (build A l).ops
  (runLinear (transposed ops)).comp ((block A l e B).comp (runLinear ops))

local notation "T" => State.mat (build A l)

private theorem split_sum (f : Fin n → ℝ) :
    ∑ i, f i = (∑ i : {i : Fin n // i ∈ l}, f i) + ∑ i, f (e i) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ l) f]
  rw [Subsingleton.elim (Subtype.fintype (fun i => i ∈ l)) (List.Subtype.fintype l)]
  apply congrArg (fun t => (∑ i : {i : Fin n // i ∈ l}, f i) + t)
  exact (Equiv.sum_comp e fun i => f i.val).symm

private theorem at_pivot (x : Vec n) {i : Fin n} (hi : i ∈ l) :
    (T *ᵥ x) i = T i i * x i := by
  rw [mulVec, dotProduct, sum_eq_single i]
  · intro j _ ne
    rw [isolated A l hi j ne.symm,zero_mul]
  · simp

variable {A} (h : Network A)
include h

private theorem zero_cross (i : Fin k) (j : {i : Fin n // i ∈ l}) : T (e i) j = 0 := by
  rw [(build_network h l).symm]
  exact isolated A l j.property _ (fun eq => (e i).property (eq ▸ j.property))

theorem network : Network (reduced A l e) := by
  have ht := build_network h l
  refine ⟨fun _ _ => ht.symm _ _,?_,?_⟩
  · intro i j ne
    exact ht.off _ _ (fun eq => ne (e.injective (Subtype.ext eq)))
  intro i
  have g := ht.ground (e i)
  rw [shift, split_sum l e] at g
  simpa only [zero_cross l e h i, sum_const_zero, zero_add] using! g

theorem gather_mul (x : Vec n) :
    gather l e (T *ᵥ x) = reduced A l e *ᵥ gather l e x := by
  funext i
  change (∑ j, T (e i) j * x j) = _
  rw [split_sum l e]
  simp only [zero_cross l e h i, zero_mul, sum_const_zero, zero_add]
  rfl

omit h in
private theorem gather_block (x : Vec n) :
    gather l e (block A l e B x) = B (gather l e x) := by
  funext i
  change scatter A l e x (B (gather l e x)) (e i) = _
  simp only [scatter, dite_eq_right (e i).property, Subtype.coe_eta, Equiv.symm_apply_apply]

private def exactPart (A : Mat n) (l : List (Fin n)) (x y : Vec n) :=
  ∑ i : {i : Fin n // i ∈ l}, (build A l).mat i i * x i * y i

private theorem pairing (x y : Vec n) :
    dotProduct (T *ᵥ x) y = exactPart A l x y +
      dotProduct (reduced A l e *ᵥ gather l e x) (gather l e y) := by
  rw [← gather_mul l e h, dotProduct, split_sum l e]
  refine congrArg (· + ∑ i, (T *ᵥ x) (e i) * y (e i)) ?_
  exact sum_congr rfl (fun i _ => by rw [at_pivot A l x i.property])

private theorem pairing_block (x y : Vec n) :
    dotProduct (T *ᵥ x) (block A l e B (T *ᵥ y)) = exactPart A l x y +
      dotProduct (reduced A l e *ᵥ gather l e x) (B (reduced A l e *ᵥ gather l e y)) := by
  rw [pairing l e h, gather_block, gather_mul l e h]
  apply congrArg (· + _)
  unfold exactPart
  apply sum_congr rfl
  intro i _
  change T i i * x i * scatter A l e _ _ i = _
  rw [scatter, dite_eq_left i.property, at_pivot A l y i.property]
  by_cases zero : T i i = 0
  · simp [zero]
  rw [mul_div_cancel_left₀ _ zero]

omit h in
private theorem exactPart_symm (A : Mat n) (x y : Vec n) :
    exactPart A l x y = exactPart A l y x :=
  sum_congr rfl fun _ _ => mul_right_comm _ _ _

private theorem exactPart_nonneg (x : Vec n) : 0 ≤ exactPart A l x x := by
  apply sum_nonneg
  intro i _
  rw [mul_assoc, ← sq]
  exact mul_nonneg ((build_network h l).diag i) (sq_nonneg _)

variable {B} {m M : ℝ} (inner : Spectrum (reduced A l e).mulVecLin B m M)
include inner

private theorem spectral_block (lo : m ≤ 1) (hi : 1 ≤ M) :
    Spectrum (State.mat (build A l)).mulVecLin (block A l e B) m M := by
  refine ⟨inner.positive,inner.ordered,?_,?_,?_,?_⟩
  · intro x y
    rw [mulVecLin_apply, mulVecLin_apply, pairing l e h, pairing l e h, exactPart_symm l A x y]
    exact congrArg (_ + ·) (inner.symm _ _)
  · intro x y
    rw [mulVecLin_apply, mulVecLin_apply, pairing_block l e B h, pairing_block l e B h,
      exactPart_symm l A x y]
    exact congrArg (_ + ·) (inner.precond _ _)
  · intro x
    rw [mulVecLin_apply, pairing l e h]
    exact add_nonneg (exactPart_nonneg l h x) (inner.nonneg _)
  intro x
  rw [mulVecLin_apply, pairing l e h, pairing_block l e B h, mul_add, mul_add]
  obtain ⟨lower,upper⟩ := inner.bounds (gather l e x)
  have fee := exactPart_nonneg l h x
  exact ⟨add_le_add (mul_le_of_le_one_left fee lo) lower,
    add_le_add (le_mul_of_one_le_left fee hi) upper⟩

/-- Lift the supplied smaller inverse through a prefix of exact Schur
eliminations. All eliminated coordinates contribute the eigenvalue one
or zero energy, so the original interval suffices when it contains one. -/
theorem spectrum (lo : m ≤ 1) (hi : 1 ≤ M) :
    Spectrum A.mulVecLin (lift A l e B) m M := by
  have full := spectral_block l e h inner lo hi
  let ops := (build A l).ops
  have form (x y : Vec n) :
      dotProduct (A *ᵥ run (transposed ops) x) (run (transposed ops) y) =
        dotProduct (T *ᵥ x) y := by
    rw [← adjoint]
    exact congrArg (fun u => dotProduct u y) (congruence h l x)
  have pre (x y : Vec n) :
      dotProduct (A *ᵥ run (transposed ops) x)
        (lift A l e B (A *ᵥ run (transposed ops) y)) =
      dotProduct (T *ᵥ x) (block A l e B (T *ᵥ y)) := by
    change dotProduct _ (run (transposed ops)
      (block A l e B (run ops (A *ᵥ run (transposed ops) y)))) = _
    rw [form]
    exact congrArg (fun u => dotProduct (T *ᵥ x) (block A l e B u)) (congruence h l y)
  refine ⟨inner.positive,inner.ordered,?_,?_,?_,?_⟩
  · intro x y
    obtain ⟨a,rfl⟩ := onto (transposed ops) x
    obtain ⟨b,rfl⟩ := onto (transposed ops) y
    rw [mulVecLin_apply,mulVecLin_apply,form,form]
    exact full.symm a b
  · intro x y
    obtain ⟨a,rfl⟩ := onto (transposed ops) x
    obtain ⟨b,rfl⟩ := onto (transposed ops) y
    rw [mulVecLin_apply,mulVecLin_apply,pre,pre]
    exact full.precond a b
  · intro x
    obtain ⟨a,rfl⟩ := onto (transposed ops) x
    rw [mulVecLin_apply,form]
    exact full.nonneg a
  intro x
  obtain ⟨a,rfl⟩ := onto (transposed ops) x
  rw [mulVecLin_apply,form,pre]
  exact full.bounds a

/-- One recursive level. Use a zero-start inner solve on the reduced
system, then transfer the lifted action to an outer matrix C that is
spectrally comparable with A. -/
theorem recursive {C : Vec n →ₗ[ℝ] Vec n} {a b ε : ℝ}
    (lo : 0 < a) (hi : a ≤ b) (small : 0 < ε) (precise : ε < 1)
    (symm : ∀ x y, dotProduct (C x) y = dotProduct (C y) x)
    (bounds : ∀ x, a * energy A.mulVecLin x ≤
        energy C x ∧
      energy C x ≤ b * energy A.mulVecLin x) :
    Spectrum C (lift A l e (inverseAction (reduced A l e).mulVecLin B m M
      (stopIndex inner.positive inner.ordered small))) (a*(1-ε)) (b*(1+ε)) :=
  (spectrum l e h (inner.refined small precise) (by linarith) (by linarith)).transfer
    lo hi symm bounds


omit inner in
/-- Full elimination gives an exact inverse on the range, including when
some diagonal pivots vanish. This is the leaf action in a recursive chain. -/
theorem direct (done : Complete l) :
    Spectrum A.mulVecLin (action (build A l).ops (pivots (build A l))) 1 1 := by
  let e : Fin 0 ≃ {i : Fin n // i ∉ l} :=
    ⟨Fin.elim0, fun i => False.elim (i.property (done _)), fun i => Fin.elim0 i,
      fun i => False.elim (i.property (done _))⟩
  have empty : Spectrum (reduced A l e).mulVecLin 0 1 1 := by
    constructor <;> simp [dotProduct]
  have eq : action (build A l).ops (pivots (build A l)) = lift A l e 0 := by
    apply LinearMap.ext
    intro x
    apply congrArg (run (transposed (build A l).ops))
    funext i
    change _ = scatter _ _ _ _ _ i
    rw [scatter, dite_eq_left (done _)]
    rfl
  rw [eq]
  exact spectrum l e h empty le_rfl le_rfl

end GraphAlgorithms.Schur.Partial
