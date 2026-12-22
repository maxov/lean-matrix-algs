/-
  Lecture pages 13 and 23. A posteriori guarantees for the rate iteration.
  We only need algebraic identities on the computed iterates. The proof
  does not require an inverse matrix, a condition number or a convergence limit.
-/
import Algorithms.Cut.Common.Theory.Certificate

namespace UniformCut.Rates
open Std Lean.Grind CutCertificate

variable {R V : Type} [CommRing R]

/-- Weighted Laplacian in the adjacency matrix convention. -/
def lap (vs : List V) (a : V → V → R) (x : V → R) (i : V) : R :=
  total vs (fun j => a i j * (x i - x j))

def sqv (x : V → R) (i : V) := x i * x i

/-- One use of the difference of squares identifies the final walk. -/
theorem weighted (vs : List V) (a : V → V → R) (x : V → R) (i : V) :
    lap vs (fun i j => a i j * (x i + x j)) x i = lap vs a (sqv x) i := by
  unfold lap sqv
  apply congrArg (total vs)
  funext j
  grind

theorem lap_const (vs : List V) (a : V → V → R) (u : R) (i : V) :
    lap vs a (fun _ => u) i = 0 := by
  apply total_zero
  intro j
  grind

def natR (k : Nat) : R := @Nat.cast R Semiring.natCast k

theorem natR_zero : (natR 0 : R) = 0 := Semiring.natCast_zero
theorem natR_succ (r : Nat) : (natR (r+1) : R) = natR r + 1 := Semiring.natCast_succ r

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem conserved (vs : List V) (a : V → V → R) (sym : ∀ i j, a i j = a j i)
    (x : V → R) : total vs (lap vs a x) = 0 := by
  let f := fun i j => a i j * (x i - x j)
  have h := total_swap vs vs f
  have anti : (fun i => total vs (fun j => f j i)) =
      (fun i => (-1:R) * total vs (f i)) := by
    funext i
    rw [← total_scale]
    apply congrArg (total vs)
    funext j
    unfold f
    rw [sym j i]
    grind
  rw [anti, total_scale] at h
  change total vs (fun i => total vs (f i)) = 0
  grind

private theorem max_attained (vs : List V) (f : V → R) (i : V) (hin : i ∈ vs) :
    ∃ m, m ∈ vs ∧ ∀ j, j ∈ vs → f j ≤ f m := by
  induction vs generalizing i with
  | nil => simp at hin
  | cons x xs ih =>
    by_cases h : ∀ j, j ∈ xs → f j ≤ f x
    · refine ⟨x, List.mem_cons_self, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with hj | hj
      · rw [hj]; exact le_refl _
      · exact h j hj
    · have hex : ∃ j, j ∈ xs ∧ f x < f j := by
        apply Classical.byContradiction
        intro hno
        apply h
        intro j hj
        by_cases hle : f j ≤ f x
        · exact hle
        · exact False.elim (hno ⟨j, hj, by grind⟩)
      obtain ⟨y, hy, hgt⟩ := hex
      obtain ⟨m, hm, hmax⟩ := ih y hy
      refine ⟨m, List.mem_cons_of_mem x hm, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with hj | hj
      · rw [hj]
        exact le_trans (Preorder.le_of_lt hgt) (hmax y hy)
      · exact hmax j hj

/-- A positive maximum of x−z witnesses an ordered pair of Laplacians. -/
theorem maximum (vs : List V) (a : V → V → R) (allV : ∀ i, i ∈ vs)
    (nonneg : ∀ i j, 0 ≤ a i j) (x z : V → R)
    (barrier : ∀ i, z i < x i → lap vs a x i < lap vs a z i) :
    ∀ i, x i ≤ z i := by
  intro i
  obtain ⟨m, _, hmax⟩ := max_attained vs (fun j => x j - z j) i (allV i)
  have compare : lap vs a z m ≤ lap vs a x m := by
    apply total_mono
    intro j
    apply OrderedRing.mul_le_mul_of_nonneg_left _ (nonneg m j)
    have := hmax j (allV j)
    grind
  have := hmax i (allV i)
  by_cases h : x i ≤ z i
  · exact h
  · have := barrier m (by grind)
    grind

private theorem square_le {x y : R} (hy : 0 ≤ y)
    (h : x*x ≤ y*y) : x ≤ y := by
  by_cases he : x ≤ y
  · exact he
  · have pos : 0 < x := by grind
    have h₁ := OrderedRing.mul_lt_mul_of_pos_right (show y < x by grind) pos
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_left (show y ≤ x by grind) hy
    grind

/-- Comparison with the preceding supersolution p uses the actual solve
    equation y*p=x². Here b is the effective right hand side. -/
theorem contraction (vs : List V) (a : V → V → R) (allV : ∀ i, i ∈ vs)
    (nonneg : ∀ i j, 0 ≤ a i j) (p x y b : V → R)
    (hp : ∀ i, 0 < p i) (hx : ∀ i, 0 ≤ x i)
    (diag : ∀ i, y i * p i = sqv x i)
    (solve : ∀ i, y i + lap vs a (sqv x) i = b i)
    (sup : ∀ i, b i ≤ p i + lap vs a (sqv p) i) :
    (∀ i, x i ≤ p i) ∧ (∀ i, b i ≤ x i + lap vs a (sqv x) i) := by
  have cmp : ∀ i, sqv x i ≤ sqv p i := by
    apply maximum vs a allV nonneg
    intro i hi
    have hlt : p i < y i := by
      by_cases h : y i ≤ p i
      · have := OrderedRing.mul_le_mul_of_nonneg_right h (Preorder.le_of_lt (hp i))
        have := diag i
        unfold sqv at *
        grind
      · grind
    have := solve i
    have := sup i
    grind
  have smaller : ∀ i, x i ≤ p i :=
    fun i => square_le (Preorder.le_of_lt (hp i)) (cmp i)
  refine ⟨smaller, ?_⟩
  intro i
  have bound : y i ≤ x i := by
    by_cases h : y i ≤ x i
    · exact h
    · have := OrderedRing.mul_le_mul_of_nonneg_left (smaller i) (hx i)
      have := OrderedRing.mul_lt_mul_of_pos_right (show x i < y i by grind) (hp i)
      have he : y i * p i = x i * x i := diag i
      grind
  rw [← solve i]; grind

/-- A uniform positive floor q survives every step. -/
theorem floor_step (vs : List V) (a : V → V → R) (allV : ∀ i, i ∈ vs)
    (nonneg : ∀ i j, 0 ≤ a i j) (p x y b : V → R) (q : R) (hq : 0 < q)
    (hp : ∀ i, q ≤ p i) (hx : ∀ i, 0 ≤ x i) (hb : ∀ i, q ≤ b i)
    (diag : ∀ i, y i * p i = sqv x i)
    (solve : ∀ i, y i + lap vs a (sqv x) i = b i) : ∀ i, q ≤ x i := by
  have cmp : ∀ i, q*q ≤ sqv x i := by
    apply maximum vs a allV nonneg (fun _ => q*q) (sqv x)
    intro i hi
    rw [lap_const]
    have ylt : y i < q := by
      by_cases h : q ≤ y i
      · have := OrderedRing.mul_le_mul_of_nonneg_right h (show 0 ≤ p i from
          le_trans (Preorder.le_of_lt hq) (hp i))
        have := OrderedRing.mul_le_mul_of_nonneg_left (hp i) (Preorder.le_of_lt hq)
        have := diag i
        grind
      · grind
    have := solve i
    have := hb i
    grind
  exact fun i => square_le (hx i) (cmp i)

/-- Cauchy--Schwarz by summing (H*xᵢ−pᵢ)²/pᵢ ≥ 0 with H the new mass. -/
theorem mass_step (vs : List V) (p x y : V → R) (hp : ∀ i, 0 < p i)
    (diag : ∀ i, y i * p i = sqv x i) (budget : total vs y ≤ 1) :
    total vs x * total vs x ≤ total vs p := by
  let H := total vs x
  have term : ∀ i, (2*H) * x i ≤ H*H * y i + p i := by
    intro i
    by_cases e : (2*H) * x i ≤ H*H * y i + p i
    · exact e
    · have ht := OrderedRing.mul_lt_mul_of_pos_right
        (show H*H * y i + p i < (2*H) * x i by grind) (hp i)
      have hsq := OrderedRing.sq_nonneg (a := H*x i - p i)
      have he : H*H * (y i * p i) = H*H * (x i * x i) :=
        congrArg (fun b => H*H * b) (diag i)
      grind
  have est := total_mono vs term
  rw [total_scale, total_add, total_scale] at est
  have endpt := OrderedRing.mul_le_mul_of_nonneg_left budget
    (show 0 ≤ H*H by have := OrderedRing.sq_nonneg (a := H); grind)
  unfold H at *
  grind

/-- h 0 is the all-ones vector. At step r (zero based), y r is the
    diagonal part of the system and h (r+1) is the nonnegative square
    root of the returned vector. The effective RHS is its actual image. -/
def effective (vs : List V) (a : V → V → R) (h y : Nat → V → R) (r : Nat)
    (i : V) : R := y r i + lap vs a (sqv (h (r+1))) i

/-- This structure accepts both exact and perturbed solves. -/
structure Trace (vs : List V) (a : V → V → R) (α : V → R) (k : Nat)
    (h y : Nat → V → R) : Prop where
  initial : h 0 = fun _ => 1
  root : ∀ r, r < k → ∀ i, 0 ≤ h (r+1) i
  diag : ∀ r, r < k → ∀ i, y r i * h r i = sqv (h (r+1)) i
  upper : ∀ r, r < k → ∀ i, effective vs a h y r i ≤ α i
  lower : ∀ r, r < k → ∀ i, α i ≤ 2 * effective vs a h y r i
  order : ∀ r, r+1 < k → ∀ i, effective vs a h y (r+1) i ≤ effective vs a h y r i

/-- Residual bound in the lecture, scaled by 4k. The target at step r
    is (4k−2r−1)α/(4k). Per-coordinate tolerance αᵢ/(4k) suffices. -/
def residual (k r : Nat) (α b : R) : R :=
  4 * natR k * b - (4*natR k - 2*natR r - 1)*α

private theorem natR_nonneg (r : Nat) : 0 ≤ (natR r : R) := by
  induction r with
  | zero => rw [natR_zero]; grind
  | succ r ih => rw [natR_succ]; grind

private theorem natR_step {k r : Nat} (hr : r < k) :
    (natR r : R)+1 ≤ natR k := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hr
  have add : (natR (r+1+t) : R) = natR (r+1) + natR t := Semiring.natCast_add _ _
  rw [ht, add, natR_succ]
  have := natR_nonneg (R := R) t
  grind

private theorem residual_bounds (k r : Nat) (α b : R) (hr : r < k)
    (ha : 0 < α) (lo : -α ≤ residual k r α b) (hi : residual k r α b ≤ α) :
    b ≤ α ∧ α ≤ 2*b := by
  have hn := natR_nonneg (R := R) r
  have hs := natR_step (R := R) hr
  have hk : 0 < (natR k : R) := by grind
  have hal := Preorder.le_of_lt ha
  have hlt := OrderedRing.mul_le_mul_of_nonneg_right hs hal
  have hgt := OrderedRing.mul_nonneg hn hal
  unfold residual at lo hi
  constructor
  · by_cases h : b ≤ α
    · exact h
    · have := OrderedRing.mul_lt_mul_of_pos_left (show α < b by grind) hk
      grind
  · by_cases h : α ≤ 2*b
    · exact h
    · have := OrderedRing.mul_lt_mul_of_pos_left (show 2*b < α by grind) hk
      grind

private theorem residual_decreases (k r : Nat) (α b c : R) (hr : r < k)
    (lo : -α ≤ residual k r α b) (hi : residual k (r+1) α c ≤ α) :
    c ≤ b := by
  have hn := natR_nonneg (R := R) r
  have hs := natR_step (R := R) hr
  have hk : 0 < (natR k : R) := by grind
  unfold residual at lo hi
  rw [natR_succ] at hi
  by_cases h : c ≤ b
  · exact h
  · have := OrderedRing.mul_lt_mul_of_pos_left (show b < c by grind) hk
    grind

theorem of_residual (vs : List V) (a : V → V → R) (α : V → R) (k : Nat)
    (h y : Nat → V → R) (pos : ∀ i, 0 < α i)
    (initial : h 0 = fun _ => 1) (root : ∀ r, r < k → ∀ i, 0 ≤ h (r+1) i)
    (diag : ∀ r, r < k → ∀ i, y r i * h r i = sqv (h (r+1)) i)
    (err : ∀ r, r < k → ∀ i,
      -α i ≤ residual k r (α i) (effective vs a h y r i) ∧
      residual k r (α i) (effective vs a h y r i) ≤ α i) :
    Trace vs a α k h y := by
  refine ⟨initial, root, diag, ?_, ?_, ?_⟩
  · intro r hr i
    exact (residual_bounds k r _ _ hr (pos i) (err r hr i).1 (err r hr i).2).1
  · intro r hr i
    exact (residual_bounds k r _ _ hr (pos i) (err r hr i).1 (err r hr i).2).2
  · intro r hr i
    have hr' : r < k := by omega
    exact residual_decreases k r _ _ _ hr' (err r hr' i).1 (err (r+1) hr i).2

theorem of_exact (vs : List V) (a : V → V → R) (α : V → R) (k : Nat)
    (h y : Nat → V → R) (pos : ∀ i, 0 < α i)
    (initial : h 0 = fun _ => 1) (root : ∀ r, r < k → ∀ i, 0 ≤ h (r+1) i)
    (diag : ∀ r, r < k → ∀ i, y r i * h r i = sqv (h (r+1)) i)
    (solve : ∀ r, r < k → ∀ i, effective vs a h y r i = α i) :
    Trace vs a α k h y := by
  refine ⟨initial, root, diag, ?_, ?_, ?_⟩
  · intro r hr i; rw [solve r hr i]; exact le_refl _
  · intro r hr i; rw [solve r hr i]; have := pos i; grind
  · intro r hr i; rw [solve (r+1) hr i, solve r (by omega) i]; exact le_refl _

/-- Quantitative floor for the diagonal and the final occupation vector. -/
theorem floor_all (vs : List V) (a : V → V → R) (α : V → R) (k : Nat)
    (h y : Nat → V → R) (allV : ∀ i, i ∈ vs) (nonneg : ∀ i j, 0 ≤ a i j)
    (run : Trace vs a α k h y) (q : R) (hq : 0 < q) (qle : q ≤ 1)
    (floor : ∀ i, 2*q ≤ α i) (r : Nat) (hr : r ≤ k) : ∀ i, q ≤ h r i := by
  induction r with
  | zero => intro i; rw [run.initial]; exact qle
  | succ r ih =>
    have rlt : r < k := hr
    apply floor_step vs a allV nonneg (h r) (h (r+1)) (y r) (effective vs a h y r)
      q hq (ih (by omega)) (run.root r rlt) _ (run.diag r rlt) (fun _ => rfl)
    intro i
    have := floor i
    have := run.lower r rlt i
    grind

theorem positive (vs : List V) (a : V → V → R) (α : V → R) (k : Nat)
    (h y : Nat → V → R) (nonneg : ∀ i j, 0 ≤ a i j) (pos : ∀ i, 0 < α i)
    (run : Trace vs a α k h y) (r : Nat) (hr : r ≤ k) : ∀ i, 0 < h r i := by
  induction r with
  | zero => intro i; rw [run.initial]; exact OrderedRing.zero_lt_one
  | succ r ih =>
    have rlt : r < k := hr
    intro i
    have h0 := run.root r rlt i
    by_cases h₀ : h (r+1) i = 0
    · have li : lap vs a (sqv (h (r+1))) i ≤ 0 := by
        have hsum := total_mono vs (fun j =>
          OrderedRing.mul_nonpos_of_nonneg_of_nonpos (nonneg i j)
            (show sqv (h (r+1)) i - sqv (h (r+1)) j ≤ 0 by
              have := OrderedRing.sq_nonneg (a := h (r+1) j)
              unfold sqv; rw [h₀]; grind))
        rw [total_zero vs _ (fun _ => rfl)] at hsum
        exact hsum
      have hi := ih (by omega) i
      have yl : 0 < y r i := by
        have := run.lower r rlt i
        unfold effective at this
        have := pos i
        grind
      have := OrderedRing.mul_pos yl hi
      have he := run.diag r rlt i
      unfold sqv at he
      rw [h₀] at he
      grind
    · grind

/-- At each step, the current occupation vector is a supersolution for
    this and all subsequent right sides. -/
theorem decreasing (vs : List V) (a : V → V → R) (α : V → R) (k : Nat)
    (h y : Nat → V → R) (allV : ∀ i, i ∈ vs) (nonneg : ∀ i j, 0 ≤ a i j)
    (pos : ∀ i, 0 < α i) (unit : total vs α = 1)
    (run : Trace vs a α k h y) (r : Nat) (hr : r < k) :
    (∀ i, h (r+1) i ≤ h r i) ∧
      ∀ i, effective vs a h y r i ≤ h (r+1) i + lap vs a (sqv (h (r+1))) i := by
  induction r with
  | zero =>
    apply contraction vs a allV nonneg (h 0) (h 1) (y 0) (effective vs a h y 0)
      (positive vs a α k h y nonneg pos run 0 (by omega)) (run.root 0 hr)
      (run.diag 0 hr) (fun _ => rfl)
    intro i
    rw [run.initial]
    change effective vs a h y 0 i ≤ 1 + lap vs a (fun _ => 1*1) i
    rw [lap_const, Semiring.add_zero, ← unit]
    exact le_trans (run.upper 0 hr i) (term_le_total vs α (fun j => Preorder.le_of_lt (pos j)) i (allV i))
  | succ r ih =>
    apply contraction vs a allV nonneg (h (r+1)) (h (r+2)) (y (r+1))
      (effective vs a h y (r+1)) (positive vs a α k h y nonneg pos run (r+1) (by omega))
      (run.root (r+1) hr) (run.diag (r+1) hr) (fun _ => rfl)
    intro i
    exact le_trans (run.order r hr i) ((ih (by omega)).2 i)

theorem mass (vs : List V) (a : V → V → R) (α : V → R) (k : Nat)
    (h y : Nat → V → R) (sym : ∀ i j, a i j = a j i)
    (nonneg : ∀ i j, 0 ≤ a i j) (pos : ∀ i, 0 < α i) (unit : total vs α = 1)
    (run : Trace vs a α k h y) (r : Nat) (hr : r < k) :
    total vs (h (r+1)) * total vs (h (r+1)) ≤ total vs (h r) := by
  apply mass_step vs (h r) (h (r+1)) (y r)
    (positive vs a α k h y nonneg pos run r (by omega)) (run.diag r hr)
  have hsum := total_mono vs (run.upper r hr)
  unfold effective at hsum
  rw [total_add, conserved vs a sym, Semiring.add_zero, unit] at hsum
  exact hsum

private theorem tower_pos (r : Nat) : 0 < (2:R)^(2^r:Nat) := by
  induction r with
  | zero => rw [Nat.pow_zero, Semiring.pow_one]; grind
  | succ r ih => rw [Nat.pow_succ, Nat.mul_two, Semiring.pow_add]; exact OrderedRing.mul_pos ih ih

/-- The bound on the number of solves is stated without logarithms. -/
theorem mass_bound (k : Nat) (M : Nat → R)
    (step : ∀ r, r < k → M (r+1) * M (r+1) ≤ M r)
    (enough : M 0 ≤ (2:R)^(2^k:Nat)) : M k ≤ 2 := by
  induction k generalizing M with
  | zero => rw [Nat.pow_zero, Semiring.pow_one] at enough; exact enough
  | succ k ih =>
    apply ih (fun r => M (r+1)) (fun r hr => step (r+1) (by omega))
    rw [Nat.pow_succ, Nat.mul_two, Semiring.pow_add] at enough
    have h := le_trans (step 0 (by omega)) enough
    have hp := tower_pos (R := R) k
    exact square_le (Preorder.le_of_lt hp) h

/-- The computed h simultaneously has positive entries at most one,
    the required one-sided comparison, and total mass at most two. -/
theorem result (vs : List V) (a : V → V → R) (α : V → R) (k : Nat)
    (h y : Nat → V → R) (allV : ∀ i, i ∈ vs) (sym : ∀ i j, a i j = a j i)
    (nonneg : ∀ i j, 0 ≤ a i j) (pos : ∀ i, 0 < α i) (unit : total vs α = 1)
    (run : Trace vs a α k h y) (enough : total vs (fun _ => (1:R)) ≤ (2:R)^(2^k:Nat)) :
    (∀ i, 0 < h k i) ∧ (∀ i, h k i ≤ 1) ∧
    (∀ i, α i ≤ 2 * (h k i + lap vs (fun i j => a i j * (h k i + h k j)) (h k) i)) ∧
    total vs (h k) ≤ 2 := by
  have down := decreasing vs a α k h y allV nonneg pos unit run
  refine ⟨positive vs a α k h y nonneg pos run k (by omega), ?_, ?_, ?_⟩
  · have up : ∀ r, r ≤ k → ∀ i, h r i ≤ 1 := by
      intro r hr
      induction r with
      | zero => intro i; rw [run.initial]; exact le_refl _
      | succ r ih =>
        intro i
        exact le_trans ((down r hr).1 i) (ih (by omega) i)
    exact up k (by omega)
  · intro i
    rw [weighted]
    cases k with
    | zero =>
      rw [run.initial]
      change α i ≤ 2 * (1 + lap vs a (fun _ => 1*1) i)
      rw [lap_const]
      have := term_le_total vs α (fun j => Preorder.le_of_lt (pos j)) i (allV i)
      grind
    | succ r =>
      have := (down r (by omega)).2 i
      have := run.lower r (by omega) i
      grind
  · apply mass_bound k (fun r => total vs (h r)) (mass vs a α k h y sym nonneg pos unit run)
    rw [run.initial]
    exact enough

end UniformCut.Rates

/-
  Existence is separate from work. The next elimination argument proves
  solvability over any ordered field. It does not model a fast SDD solver.
-/
namespace UniformCut.Rates
open Std Lean.Grind CutCertificate
variable {V R : Type} [Field R]

private theorem sum_ext (vs : List V) (f g : V → R) (same : ∀ i, i ∈ vs → f i = g i) :
    total vs f = total vs g := by
  induction vs with
  | nil => rfl
  | cons i vs ih =>
    rw [total, total, same i List.mem_cons_self]
    rw [ih (fun j h => same j (List.mem_cons_of_mem i h))]

private theorem row (vs : List V) (w x : V → R) (z : R) :
    total vs (fun j => w j * (z - x j)) =
      z * total vs w - total vs (fun j => w j * x j) := by
  have point : (fun j => w j * (z - x j)) =
      (fun j => z * w j + (-1:R) * (w j * x j)) := by funext j; grind
  rw [point, total_add, total_scale, total_scale]
  grind

private theorem lap_update (vs : List V) (a : V → V → R) (c x : V → R) (v i : V) :
    lap vs (fun r j => a r j + c r * a v j) x i =
      lap vs a x i + c i * (x i * total vs (a v) - total vs (fun j => a v j * x j)) := by
  unfold lap
  rw [← row, ← total_scale, ← total_add]
  apply congrArg (total vs)
  funext j
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem pivot (vs : List V) (w : V → R) (d : R) (hd : 0 < d)
    (hw : ∀ j, 0 ≤ w j) : 0 < d + total vs w := by
  have hm := total_mono vs hw
  rw [total_zero vs _ (fun _ => rfl)] at hm
  grind

/-- Eliminate the first vertex. Its positive diagonal ensures a positive
    pivot. The reduced system retains a nonnegative Laplacian and a positive
    diagonal. This also works for nonsymmetric nonnegative adjacency data. -/
theorem solve_on (vs : List V) (a : V → V → R) (d b : V → R)
    (distinct : vs.Nodup) (nonneg : ∀ i j, 0 ≤ a i j) (pos : ∀ i, 0 < d i) :
    ∃ x : V → R, ∀ i, i ∈ vs → d i * x i + lap vs a x i = b i := by
  induction vs generalizing a d b with
  | nil => exact ⟨fun _ => 0, by simp⟩
  | cons v vs ih =>
    let D := d v + total vs (a v)
    have hD : 0 < D := pivot vs (a v) (d v) (pos v) (nonneg v)
    let c := fun i => a i v * D⁻¹
    have hc : ∀ i, 0 ≤ c i := fun i => OrderedRing.mul_nonneg (nonneg i v)
      (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hD))
    let a' := fun i j => a i j + c i * a v j
    let d' := fun i => d i + c i * d v
    let b' := fun i => b i + c i * b v
    have ha' : ∀ i j, 0 ≤ a' i j := by
      intro i j
      have h := OrderedRing.mul_nonneg (hc i) (nonneg v j)
      have := nonneg i j
      unfold a'
      grind
    have hd' : ∀ i, 0 < d' i := by
      intro i
      have h := OrderedRing.mul_nonneg (hc i) (Preorder.le_of_lt (pos v))
      have := pos i
      unfold d'
      grind
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp distinct
    obtain ⟨x, hx⟩ := ih a' d' b' hd ha' hd'
    let t := total vs (fun j => a v j * x j)
    let z := D⁻¹ * (b v + t)
    letI := Classical.typeDecidableEq V
    let u := fun i => if i = v then z else x i
    have huv : u v = z := by simp [u]
    have ho : ∀ i, i ∈ vs → u i = x i := by
      intro i hi
      have ine : i ≠ v := by intro he; rw [he] at hi; exact hn hi
      simp [u, ine]
    refine ⟨u, ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with he | he
    · subst i
      have aux : total vs (fun j => a v j * u j) = t := by
        apply sum_ext
        intro j hj
        rw [ho j hj]
      have hz : D * z = b v + t := by
        unfold z
        rw [← Semiring.mul_assoc, Field.mul_inv_cancel (Preorder.ne_of_gt hD), Semiring.one_mul]
      unfold D at hz
      unfold lap
      rw [total, row, aux, huv]
      grind
    · have same : lap vs a u i = lap vs a x i := by
        apply sum_ext
        intro j hj
        rw [ho i he, ho j hj]
      have old := hx i he
      unfold d' a' b' at old
      rw [lap_update] at old
      have split : lap (v :: vs) a u i = a i v * (u i - u v) + lap vs a u i := rfl
      rw [split, same, ho i he, huv]
      have hcD : c i * D = a i v := by
        unfold c
        rw [Semiring.mul_assoc, Field.inv_mul_cancel (Preorder.ne_of_gt hD), Semiring.mul_one]
      have h₁ : c i * D * x i = a i v * x i := by rw [hcD]
      have h₂ : a i v * z = c i * (b v + t) := by
        unfold z c
        rw [Semiring.mul_assoc]
      unfold D at h₁
      unfold t at h₂
      grind

theorem solve (vs : List V) (a : V → V → R) (d b : V → R)
    (allV : ∀ i, i ∈ vs) (distinct : vs.Nodup) (nonneg : ∀ i j, 0 ≤ a i j)
    (pos : ∀ i, 0 < d i) :
    ∃ x : V → R, ∀ i, d i * x i + lap vs a x i = b i := by
  obtain ⟨x, hx⟩ := solve_on vs a d b distinct nonneg pos
  exact ⟨x, fun i => hx i (allV i)⟩

theorem solve_mono (vs : List V) (a : V → V → R) (d x y : V → R)
    (allV : ∀ i, i ∈ vs) (nonneg : ∀ i j, 0 ≤ a i j) (pos : ∀ i, 0 < d i)
    (le : ∀ i, d i * x i + lap vs a x i ≤ d i * y i + lap vs a y i) :
    ∀ i, x i ≤ y i := by
  apply maximum vs a allV nonneg
  intro i hi
  have h := OrderedRing.mul_lt_mul_of_pos_left hi (pos i)
  have := le i
  grind

theorem solve_unique (vs : List V) (a : V → V → R) (d x y : V → R)
    (allV : ∀ i, i ∈ vs) (nonneg : ∀ i j, 0 ≤ a i j) (pos : ∀ i, 0 < d i)
    (eq : ∀ i, d i * x i + lap vs a x i = d i * y i + lap vs a y i) : x = y := by
  have xy := solve_mono vs a d x y allV nonneg pos (fun i => by rw [eq i]; exact le_refl _)
  have yx := solve_mono vs a d y x allV nonneg pos (fun i => by rw [eq i]; exact le_refl _)
  funext i
  have := xy i
  have := yx i
  grind

theorem solve_nonneg (vs : List V) (a : V → V → R) (d x : V → R)
    (allV : ∀ i, i ∈ vs) (nonneg : ∀ i j, 0 ≤ a i j) (pos : ∀ i, 0 < d i)
    (b : ∀ i, 0 ≤ d i * x i + lap vs a x i) : ∀ i, 0 ≤ x i := by
  apply solve_mono vs a d (fun _ => 0) x allV nonneg pos
  intro i
  rw [lap_const, Semiring.mul_zero, Semiring.add_zero]
  exact b i

theorem solve_positive (vs : List V) (a : V → V → R) (d x : V → R)
    (allV : ∀ i, i ∈ vs) (nonneg : ∀ i j, 0 ≤ a i j) (pos : ∀ i, 0 < d i)
    (b : ∀ i, 0 < d i * x i + lap vs a x i) : ∀ i, 0 < x i := by
  have hx := solve_nonneg vs a d x allV nonneg pos (fun i => Preorder.le_of_lt (b i))
  intro i
  have := hx i
  by_cases h : x i = 0
  · have li : lap vs a x i ≤ 0 := by
      have hsum := total_mono vs (fun j =>
        OrderedRing.mul_nonpos_of_nonneg_of_nonpos (nonneg i j)
          (show x i - x j ≤ 0 by have := hx j; grind))
      rw [total_zero vs _ (fun _ => rfl)] at hsum
      exact hsum
    have hb := b i
    rw [h, Semiring.mul_zero] at hb
    grind
  · grind

/-- Positivity is established directly for the candidate returned by the
    approximate solver, before any square root is taken. -/
theorem raw_positive (vs : List V) (a : V → V → R) (d x α : V → R)
    (allV : ∀ i, i ∈ vs) (nonneg : ∀ i j, 0 ≤ a i j) (pos : ∀ i, 0 < d i)
    (ha : ∀ i, 0 < α i) (k r : Nat) (hr : r < k)
    (err : ∀ i, -α i ≤ residual k r (α i) (d i * x i + lap vs a x i) ∧
      residual k r (α i) (d i * x i + lap vs a x i) ≤ α i) : ∀ i, 0 < x i := by
  apply solve_positive vs a d x allV nonneg pos
  intro i
  have := (residual_bounds k r _ _ hr (ha i) (err i).1 (err i).2).2
  have := ha i
  grind

private theorem exact_step (vs : List V) (a : V → V → R) (α : V → R)
    (allV : ∀ i, i ∈ vs) (distinct : vs.Nodup) (nonneg : ∀ i j, 0 ≤ a i j)
    (pos : ∀ i, 0 < α i)
    (roots : ∀ x : R, 0 ≤ x → ∃ y : R, 0 ≤ y ∧ y*y = x)
    (p : V → R) (hp : ∀ i, 0 < p i) :
    ∃ h : V → R, (∀ i, 0 < h i) ∧
      ∀ i, (p i)⁻¹ * sqv h i + lap vs a (sqv h) i = α i := by
  let d := fun i => (p i)⁻¹
  have hd : ∀ i, 0 < d i := fun i => Field.IsOrdered.inv_pos_iff.mpr (hp i)
  obtain ⟨x, hx⟩ := solve vs a d α allV distinct nonneg hd
  have xpos := solve_positive vs a d x allV nonneg hd (fun i => by rw [hx i]; exact pos i)
  have has := fun i => roots (x i) (Preorder.le_of_lt (xpos i))
  let h := fun i => Classical.choose (has i)
  have spec : ∀ i, 0 ≤ h i ∧ h i * h i = x i := fun i => Classical.choose_spec (has i)
  have hpos : ∀ i, 0 < h i := by
    intro i
    obtain ⟨nn, eq⟩ := spec i
    have := xpos i
    by_cases he : h i = 0
    · rw [he, Semiring.zero_mul] at eq
      grind
    · grind
  have sq : sqv h = x := funext (fun i => (spec i).2)
  refine ⟨h, hpos, ?_⟩
  intro i
  rw [sq]
  exact hx i

/-- There is an exact full trace for every finite horizon. Only square roots
    of nonnegative scalars are assumed in addition to ordered field laws. -/
theorem trace_exists (vs : List V) (a : V → V → R) (α : V → R) (k : Nat)
    (allV : ∀ i, i ∈ vs) (distinct : vs.Nodup) (nonneg : ∀ i j, 0 ≤ a i j)
    (pos : ∀ i, 0 < α i)
    (roots : ∀ x : R, 0 ≤ x → ∃ y : R, 0 ≤ y ∧ y*y = x) :
    ∃ h y : Nat → V → R, Trace vs a α k h y ∧
      ∀ r i, effective vs a h y r i = α i := by
  let S := {p : V → R // ∀ i, 0 < p i}
  have has := fun p : S => exact_step vs a α allV distinct nonneg pos roots p.val p.property
  let next := fun p : S =>
    (⟨Classical.choose (has p), (Classical.choose_spec (has p)).1⟩ : S)
  let start := (⟨fun _ => (1:R), fun _ => OrderedRing.zero_lt_one⟩ : S)
  let state : Nat → S := Nat.rec start (fun _ p => next p)
  let h := fun r => (state r).val
  let y := fun r i => (h r i)⁻¹ * sqv (h (r+1)) i
  have diag : ∀ r i, y r i * h r i = sqv (h (r+1)) i := by
    intro r i
    have nn : h r i ≠ 0 := Preorder.ne_of_gt ((state r).property i)
    unfold y
    rw [CommRing.mul_comm, ← Semiring.mul_assoc, Field.mul_inv_cancel nn, Semiring.one_mul]
  have exact_rhs : ∀ r i, effective vs a h y r i = α i := fun r i =>
    (Classical.choose_spec (has (state r))).2 i
  refine ⟨h, y, ?_, exact_rhs⟩
  exact of_exact vs a α k h y pos rfl
    (fun r _ i => Preorder.le_of_lt ((state (r+1)).property i))
    (fun r _ => diag r) (fun r _ => exact_rhs r)

theorem exists_rates (vs : List V) (a : V → V → R) (α : V → R) (k : Nat)
    (allV : ∀ i, i ∈ vs) (distinct : vs.Nodup) (sym : ∀ i j, a i j = a j i)
    (nonneg : ∀ i j, 0 ≤ a i j) (pos : ∀ i, 0 < α i) (unit : total vs α = 1)
    (roots : ∀ x : R, 0 ≤ x → ∃ y : R, 0 ≤ y ∧ y*y = x)
    (enough : total vs (fun _ => (1:R)) ≤ (2:R)^(2^k:Nat)) :
    ∃ f : V → R, (∀ i, 0 < f i) ∧ (∀ i, f i ≤ 1) ∧
    (∀ i, α i ≤ 2 * (f i + lap vs (fun i j => a i j * (f i + f j)) f i)) ∧
    total vs f ≤ 2 := by
  obtain ⟨h, y, run, _⟩ := trace_exists vs a α k allV distinct nonneg pos roots
  exact ⟨h k, result vs a α k h y allV sym nonneg pos unit run enough⟩

end UniformCut.Rates
