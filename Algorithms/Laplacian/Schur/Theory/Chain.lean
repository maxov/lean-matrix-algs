import Algorithms.Laplacian.Schur.Theory.Partial

/-!
# Recursive preconditioner chains

A chain specifies a network to partially eliminate at each level. The
remaining matrix is preconditioned by the next level and solved by
Chebyshev iteration. The last level uses full elimination. The spectrum
certificate needs only local comparisons and a valid elimination order at
the leaf. Query prices account for all nested matrix products and edits.
-/
noncomputable section
namespace GraphAlgorithms.Schur

open Matrix MatrixAlgorithms.SparseFactor
open MatrixAlgorithms (Vec)
open MatrixAlgorithms.Chebyshev (Spectrum inverseAction energy stopIndex solveWith
  solveWith_cost steps stopIndex_le)

/-- Each child is indexed by the actual number of surviving vertices. -/
inductive Chain : ℕ → Type
  | direct {n} (A : Mat n) (l : List (Fin n)) : Chain n
  | nested {n k} (A : Mat n) (l : List (Fin n)) (e : Fin k ≃ {i : Fin n // i ∉ l})
      (child : Chain k) (m M : ℝ) (j : ℕ) : Chain n

namespace Chain
variable {n : ℕ} {A : Mat n} {l : List (Fin n)} {m M : ℝ} {c : Chain n}

def action : {n : ℕ} → Chain n → Vec n →ₗ[ℝ] Vec n
  | _, .direct A l => MatrixAlgorithms.SparseFactor.action (build A l).ops (pivots (build A l))
  | _, .nested A l e child m M j =>
    Partial.lift A l e (inverseAction (Partial.reduced A l e).mulVecLin child.action m M j)

/-- Local conditions for solving a matrix with a chain. The child solves
the reduced system. The comparison relates the parent system to its
chosen network before pivoting. -/
inductive Valid : {n : ℕ} → Chain n → Mat n → ℝ → ℝ → Prop
  | direct {n : ℕ} {A : Mat n} {l : List (Fin n)} (h : Network A) (done : Complete l) :
      Valid (.direct A l) A 1 1
  | nested {n k : ℕ} {A C : Mat n} {l : List (Fin n)} {e : Fin k ≃ {i : Fin n // i ∉ l}}
      {child : Chain k} {m M a b ε : ℝ}
      (h : Network A) (lo : 0 < a) (hi : a ≤ b) (small : 0 < ε) (precise : ε < 1)
      (symm : ∀ x y, dotProduct (C *ᵥ x) y = dotProduct (C *ᵥ y) x)
      (bounds : ∀ x, a * energy A.mulVecLin x ≤ energy C.mulVecLin x ∧
        energy C.mulVecLin x ≤ b * energy A.mulVecLin x)
      (inner : Valid child (Partial.reduced A l e) m M) (pos : 0 < m) (ord : m ≤ M) :
      Valid (.nested A l e child m M (stopIndex pos ord small)) C (a*(1-ε)) (b*(1+ε))

/-- The local errors need not be summed over the depth. Every successful
inner solve resets the interval to 1 ± ε before the next lift. -/
theorem Valid.spectrum (v : Valid c A m M) : Spectrum A.mulVecLin c.action m M := by
  induction v with
  | direct h done => exact Partial.direct _ h done
  | nested h lo hi small precise symm bounds inner pos ord ih =>
    exact Partial.recursive _ _ h ih lo hi small precise symm bounds


variable {W : Type*} [AddCommMonoid W] (price : ∀ {n}, Mat n → W) (edit : W)

private def runWith (ops : List (Edit n)) (b : Vec n) (s : W) : Vec n × W :=
  ops.foldl (fun p o => (o.apply p.1, p.2 + edit)) (b,s)

private theorem runWith_eq (ops : List (Edit n)) (b : Vec n) (s : W) :
    runWith edit ops b s = (run ops b,s + ops.length • edit) := by
  induction ops generalizing b s with
  | nil => simp [runWith, run]
  | cons o ops ih =>
    change runWith edit ops (o.apply b) (s+edit) = _
    rw [ih, List.length_cons, succ_nsmul, add_comm (_ • edit), ← add_assoc]
    rfl

/-- Thread an additive query counter through each elementary edit,
matrix multiplication and nested invocation. The chain and all its
elimination data are mathematical inputs. -/
def query : {n : ℕ} → Chain n → Vec n → W → Vec n × W
  | _, .direct A l, b, s =>
    let f := build A l
    let (y,t) := runWith edit f.ops b s
    runWith edit (transposed f.ops) (divide (pivots f) y) t
  | _, .nested A l e child m M j, b, s =>
    let ops := (build A l).ops
    let S := Partial.reduced A l e
    let (y,t) := runWith edit ops b s
    let (u,w) := solveWith (fun x r => (S *ᵥ x, r + price S))
      (query child) (Partial.gather l e y) 0 m M j t
    runWith edit (transposed ops) (Partial.scatter A l e y u) w

/-- Exact matrix and edit charges. This omits construction of the chain,
vector arithmetic, gathering and scattering. -/
def cost : {n : ℕ} → Chain n → W
  | _, .direct A l => (2 * (build A l).ops.length) • edit
  | _, .nested A l e child _ _ j =>
    (2 * (build A l).ops.length) • edit + j • (price (Partial.reduced A l e) + cost child)

theorem query_eq (c : Chain n) (b : Vec n) (s : W) :
    query price edit c b s = (c.action b, s + cost price edit c) := by
  induction c generalizing s with
  | direct A l =>
    simp only [query, runWith_eq, cost, transposed, List.length_map, List.length_reverse,
      two_mul, add_smul, add_assoc]
    rfl
  | nested A l e child m M j ih =>
    simp only [query, runWith_eq, funext fun x => funext (ih x)]
    let S := Partial.reduced A l e
    rw [solveWith_cost _ 0 m M (fun x => S *ᵥ x) child.action
      (fun _ => price S) (fun _ => cost price edit child)]
    simp only [cost, transposed, List.length_map, List.length_reverse,
      Finset.sum_const, Finset.card_range, two_mul, add_smul]
    apply Prod.ext
    · rfl
    simp only
    abel


/-- Solve the original system with the chain as preconditioner. -/
def iterate (c : Chain n) (A : Mat n) (b x : Vec n) (m M : ℝ) (k : ℕ) : Vec n × W :=
  solveWith (fun y s => (A *ᵥ y,s + price A)) (query price edit c) b x m M k 0

theorem iterate_eq (c : Chain n) (A : Mat n) (b x : Vec n) (m M : ℝ) (k : ℕ) :
    iterate price edit c A b x m M k =
      (MatrixAlgorithms.Chebyshev.solve A.mulVecLin c.action b x m M k,
        k • (price A + cost price edit c)) := by
  rw [iterate, funext fun y => funext (query_eq price edit c y)]
  rw [solveWith_cost b x m M (fun y => A *ᵥ y) c.action
    (fun _ => price A) (fun _ => cost price edit c)]
  simp only [Finset.sum_const, Finset.card_range, zero_add]
  rfl

/-- For locally certified chains, termination at the exact tolerance
test gives relative energy-norm accuracy and the stated query counts.
The test depends solely on interval endpoints and accuracy. -/
theorem Valid.approximate (v : Valid c A m M) {ε : ℝ} (he : 0 < ε)
    {b z : Vec n} (x : Vec n) (consistent : A *ᵥ z = b) :
    let k := stopIndex v.spectrum.positive v.spectrum.ordered he
    let p := iterate price edit c A b x m M k
    Real.sqrt (energy A.mulVecLin (p.1 - z)) ≤ ε * Real.sqrt (energy A.mulVecLin (x-z)) ∧
      p.2 = k • (price A + cost price edit c) ∧ k ≤ steps m M ε := by
  simp only [iterate_eq]
  exact ⟨v.spectrum.stopped _ _ he x consistent,trivial,stopIndex_le _ _ he⟩


section
variable (charge budget : ∀ {n}, Mat n → ℕ) (fee : ℕ)

/-- Check each level independently. Its own matrix and edit charges fit
the budget. All calls it makes to the child jointly consume at most half
the budget, when each child call is priced at the child's budget. -/
def Geometric : {n : ℕ} → Chain n → Mat n → Prop
  | _, .direct A l, C => charge C + 2 * (build A l).ops.length * fee ≤ budget C
  | _, .nested A l e child _ _ j, C =>
    let S := Partial.reduced A l e
    charge C + 2 * (build A l).ops.length * fee ≤ budget C ∧
      2 * j * budget S ≤ budget C ∧ Geometric child S

theorem Geometric.bound (h : Geometric charge budget fee c A) :
    charge A + cost charge fee c ≤ 2 * budget A := by
  induction c with
  | direct A l =>
    simp only [Geometric, cost, smul_eq_mul] at h ⊢
    omega
  | nested A l e child m M j ih =>
    obtain ⟨localCost,shrink,rest⟩ := h
    have calls := Nat.mul_le_mul_left j (ih rest)
    rw [← Nat.mul_assoc j 2, Nat.mul_comm j 2] at calls
    rw [cost, smul_eq_mul, smul_eq_mul, ← Nat.add_assoc, two_mul (budget _)]
    exact Nat.add_le_add localCost (calls.trans shrink)

/-- If budgets contract fast enough to cover the recursion, the solve's
total query charge is at most twice the root budget per outer iteration. -/
theorem Geometric.total (h : Geometric charge budget fee c A) (v : Valid c A m M)
    {ε : ℝ} (he : 0 < ε) (b x : Vec n) :
    let k := stopIndex v.spectrum.positive v.spectrum.ordered he
    (iterate charge fee c A b x m M k).2 ≤ steps m M ε * (2 * budget A) := by
  simp only [iterate_eq, smul_eq_mul]
  exact Nat.mul_le_mul (stopIndex_le _ _ he) (h.bound charge budget fee)

end

end Chain
end GraphAlgorithms.Schur
