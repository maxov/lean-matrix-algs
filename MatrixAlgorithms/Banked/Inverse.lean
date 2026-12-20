import MatrixAlgorithms.Banked.Dense
import MatrixAlgorithms.GaussJordan

namespace RealRAM.Dense
open Matrix MatrixAlgorithms.Elimination
noncomputable section
variable {n : ℕ} {s t : Memory} {A X : Mat n n} {b v : Vec n}

/-- Keep both square dimensions in the usual dense header. Bank 1
holds the input and bank 5 holds a right-hand side, if any. -/
structure Input (A : Mat n n) (b : Vec n) (s : Memory) : Prop where
  rows : s.nat 0 0 = n
  cols : s.nat 0 1 = n
  mat : Holds 1 (flat A) s
  rhs : Holds 5 b s

theorem Input.keep {a : BankId} (h : Input A b s) (f : ScalarFrame a s t)
    (one : 1 ≠ a) (five : 5 ≠ a) : Input A b t :=
  ⟨by rw [f.nat, h.rows], by rw [f.nat, h.cols], f.keep one h.mat, f.keep five h.rhs⟩

/-- In the inner loop, index 1 is the outer pivot number. -/
def pivotIdx : NatExpr 2 true := NatExpr.index 1
def rowIdx : NatExpr 2 true := NatExpr.quot idx (header 1)
def colIdx : NatExpr 2 true := NatExpr.rem idx (header 1)
def colTerm := ScalarExpr.mul (.load 2 idx) (.load 1 (offset (header 1) colIdx pivotIdx))

def getColumn := rowSum (header 0) 1 3 colTerm

theorem column_spec (k : Fin n) (h : Input A b s) (hx : Holds 2 (flat X) s) :
    Hoare getColumn (· = s) (fun t => ScalarFrame 3 s t ∧ Holds 3 (column A X k) t)
      (rowTime (header 0) 1 n n colTerm) (RealRAM.push k.val emptyEnv) := by
  refine row_spec (RealRAM.push k.val emptyEnv) s (header 0) 1 3 colTerm
    (fun i j => X i j * A j k) ?_ ?_
  · intro t f
    have g := h.keep f (by decide) (by decide)
    exact ⟨g.rows, g.cols, fun _ => g.cols⟩
  intro l t f
  have g := h.keep f (by decide) (by decide)
  change t.scalar 2 l * t.scalar 1 (k.val + t.nat 0 1 * (l.val % t.nat 0 1)) = _
  rw [g.cols]
  exact congrArg₂ (· * ·) (f.keep (by decide) hx l) (cell g.mat l.modNat k)

/-- Truncated subtraction computes the Kronecker delta from addresses. -/
def deltaExpr := ScalarExpr.cast (.sub (.lit 1)
  (.add (.sub rowIdx pivotIdx) (.sub pivotIdx rowIdx)))

theorem delta_eval (k : Fin n) (l : Fin (n*n)) (h : s.nat 0 1 = n) :
    deltaExpr.read (RealRAM.push l.val (RealRAM.push k.val emptyEnv)) s = (1 : Mat n n) l.divNat k := by
  change ((1 - (l.val / s.nat 0 1 - k.val + (k.val - l.val / s.nat 0 1)) : ℕ) : ℝ) = _
  rw [h, Matrix.one_apply]
  split
  next he =>
    have eq : l.val / n = k.val := congrArg Fin.val he
    simp [eq]
  next he =>
    have ne : l.val / n ≠ k.val := fun eq => he (Fin.ext eq)
    rw [show 1 - (l.val / n - k.val + (k.val - l.val / n)) = 0 by omega]
    simp

def updateTerm := ScalarExpr.add (.load 2 idx)
  (.mul (.div (.sub deltaExpr (.load 3 rowIdx)) (.load 3 pivotIdx))
    (.load 2 (offset (header 1) pivotIdx colIdx)))

def applyRows := tabulate cells 4 updateTerm

theorem update_spec (k : Fin n) (h : Input A b s) (hx : Holds 2 (flat X) s) (hv : Holds 3 v s) :
    Hoare applyRows (· = s) (fun t => ScalarFrame 4 s t ∧ Holds 4 (flat (eliminate X v k)) t)
      (tabCost cells (n*n) updateTerm) (RealRAM.push k.val emptyEnv) := by
  refine tabulate_spec (RealRAM.push k.val emptyEnv) s cells 4 updateTerm (flat (eliminate X v k))
    (congrArg₂ (· * ·) h.rows h.cols) ?_
  intro l t f _
  have g := h.keep f (by decide) (by decide)
  have tx := f.keep (by decide) hx
  have tv := f.keep (by decide) hv
  change t.scalar 2 l + (deltaExpr.read (RealRAM.push l.val (RealRAM.push k.val emptyEnv)) t - t.scalar 3 (l.val / t.nat 0 1)) /
      t.scalar 3 k * t.scalar 2 (l.val % t.nat 0 1 + t.nat 0 1 * k.val) = _
  rw [delta_eval k l g.cols, g.cols, tx l, tv k]
  have rv : t.scalar 3 (l.val / n) = v l.divNat := tv l.divNat
  have rc : t.scalar 2 (l.val % n + n * k.val) = X k l.modNat := cell tx k l.modNat
  rw [rv, rc]
  rfl

def copyBack : Extended 1 := tabulate cells 2 (.load 4 idx)

theorem copyBack_spec (k : Fin n) (h : Input A b s) (hx : Holds 4 (flat X) s) :
    Hoare copyBack (· = s) (fun t => ScalarFrame 2 s t ∧ Holds 2 (flat X) t)
      (6 + n*n * 6) (RealRAM.push k.val emptyEnv) :=
  tabulate_spec (RealRAM.push k.val emptyEnv) s cells 2 (.load 4 idx) (flat X)
    (congrArg₂ (· * ·) h.rows h.cols) (fun i _ f _ => f.keep (by decide) hx i)

def stage := getColumn ;; applyRows ;; copyBack

def stageTime (n : ℕ) := rowTime (header 0) 1 n n colTerm +
  (tabCost cells (n*n) updateTerm + (6 + n*n * 6))

def invariant (A : Mat n n) (b : Vec n) (k : ℕ) : Assertion :=
  fun s => Input A b s ∧ ∃ X, Reduced A X k ∧ Holds 2 (flat X) s

/-- An iteration has the same memory and cost guarantees even if the
pivot vanishes. Bank 3 retains the column for a caller checking pivots. -/
theorem stage_effect (k : Fin n) (h : Input A b s) (hx : Holds 2 (flat X) s) :
    Hoare stage (· = s) (fun t => Input A b t ∧
      Holds 2 (flat (eliminate X (column A X k) k)) t ∧
      Holds 3 (column A X k) t ∧ t.scalar 6 = s.scalar 6) (stageTime n) (RealRAM.push k.val emptyEnv) := by
  apply (column_spec k h hx).bind
  rintro t ⟨f, hv⟩
  have ht := h.keep f (by decide) (by decide)
  apply (update_spec k ht (f.keep (by decide) hx) hv).bind
  rintro u ⟨g, hu⟩
  have gu := ht.keep g (by decide) (by decide)
  apply (copyBack_spec k gu hu).post
  rintro w ⟨fw, hw⟩
  exact ⟨gu.keep fw (by decide) (by decide), hw,
    fw.keep (by decide) (g.keep (by decide) hv),
    by rw [fw.scalar 6 (by decide), g.scalar 6 (by decide), f.scalar 6 (by decide)]⟩

theorem stage_spec (inv : IsUnit A.det) (b : Vec n) (k : Fin n) :
    Hoare stage (invariant A b k.val) (invariant A b (k.val+1)) (stageTime n) (RealRAM.push k.val emptyEnv) := by
  apply liftHoare
  rintro s ⟨h, X, done, hx⟩
  apply (stage_effect k h hx).post
  exact fun _ ht => ⟨ht.1, _, reduce_step inv k done, ht.2.1⟩

def inverse := trans 1 2 ;; Code.forRange (header 0) stage
def invTime (n : ℕ) := (6 + n*n * 17) + (3 + n * (stageTime n + 2))

theorem inverse_spec (inv : IsUnit A.det) (b : Vec n) :
    Hoare inverse (Input A b) (fun t => Input A b t ∧ Holds 2 (flat A⁻¹) t) (invTime n) := by
  have init : Hoare (trans 1 2) (Input A b) (invariant A b 0) (6 + n*n * 17) := by
    apply liftHoare
    intro u h
    apply (trans_spec 1 2 A h.rows h.cols (by decide) h.mat).post
    rintro t ⟨f, ht⟩
    exact ⟨h.keep f (by decide) (by decide), _, start A, ht⟩
  apply init.seq
  apply (Hoare.loop_const (header 0) n (invariant A b) (stageTime n)
    (P := invariant A b 0) (e := emptyEnv) (p := stage)
    (fun _ h => ⟨h.1.rows, h⟩) (fun i hi => stage_spec inv b ⟨i,hi⟩)).post
  rintro t ⟨ht, X, done, hx⟩
  rw [finish inv done] at hx
  exact ⟨ht, hx⟩

def solve := inverse ;; rowSum (header 0) 1 6 (mvTerm 2 5)
def solveTime (n : ℕ) := invTime n + rowTime (header 0) 1 n n (mvTerm 2 5)

theorem solve_eq (inv : IsUnit A.det) (b : Vec n) :
    Hoare solve (Input A b) (fun t => t.nat 0 0 = n ∧ Holds 6 (A⁻¹ *ᵥ b) t) (solveTime n) := by
  apply (inverse_spec inv b).bind
  rintro u ⟨h, hx⟩
  apply (mulVec_spec 2 5 6 A⁻¹ b h.rows h.cols (by decide) (by decide) hx h.rhs).post
  intro t ht
  exact ⟨by rw [ht.1.nat, h.rows], ht.2⟩

theorem solve_spec (inv : IsUnit A.det) (b : Vec n) :
    Hoare solve (Input A b)
      (fun t => ∃ x, Holds 6 x t ∧ A *ᵥ x = b) (solveTime n) := by
  apply (solve_eq inv b).post
  intro t ht
  exact ⟨_, ht.2, by rw [mulVec_mulVec, Matrix.mul_nonsing_inv A inv, one_mulVec]⟩

theorem inv_polynomial (n : ℕ) : invTime n = 9 + 23*n + 22*n^2 + 75*n^3 := by
  change (6 + n*n*17) + (3 + n * ((3 + n*5 + (6 + n*n*26) +
    (6 + n*n*43 + (6 + n*n*6))) + 2)) = _
  ring

theorem solve_polynomial (n : ℕ) : solveTime n = 18 + 28*n + 43*n^2 + 75*n^3 := by
  change invTime n + (3 + n*5 + (6 + n*n*21)) = _
  rw [inv_polynomial]
  ring

theorem cubic_bound (n : ℕ) (hn : 1 ≤ n) :
    invTime n ≤ 164 * n^3 ∧ solveTime n ≤ 164 * n^3 := by
  rw [inv_polynomial, solve_polynomial]
  have h₂ : n ≤ n^2 := by simpa [pow_two] using Nat.mul_le_mul_left n hn
  have h₃ : n^2 ≤ n^3 := by rw [pow_succ n 2]; simpa using Nat.mul_le_mul_left (n^2) hn
  omega

theorem solve_cast {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : Matrix (Fin n) (Fin n) K) (f : K →+* ℝ) (inv : IsUnit A.det) (b : Fin n → K) :
    Hoare solve (Input (A.map f) (f ∘ b))
      (fun s => s.nat 0 0 = n ∧ Holds 6 (f ∘ (gaussJordan A *ᵥ b)) s) (solveTime n) := by
  rw [solve_map A f inv]
  exact solve_eq (Matrix.isUnit_det_of_left_inverse (gaussJordan_map_mul A f inv)) _

end
end RealRAM.Dense
