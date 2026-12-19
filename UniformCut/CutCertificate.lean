/-
  Deterministic cut certificate for uniform sparsest cut, lecture pp. 20–21.
  Only the standard library is needed. All graph-specific hypotheses are explicit.

  R can be any linearly ordered commutative ring in Lean's Grind hierarchy.
  We use sums over rounds instead of averages and supply reciprocal capacities
  as cut data. This avoids division and a dependency on a real number library.
-/
import Std

namespace UniformCut.CutCertificate
open Std Lean.Grind

variable {R : Type} [CommRing R]
variable {V T I E : Type}

def total (xs : List T) (f : T → R) : R :=
  match xs with
  | [] => 0
  | x :: rest => f x + total rest f

theorem total_add (xs : List T) (f g : T → R) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih => simp only [total, ih]; grind

theorem total_scale (xs : List T) (a : R) (f : T → R) :
    total xs (fun i => a * f i) = a * total xs f := by
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih => simp only [total, ih]; grind

theorem total_zero (xs : List T) (f : T → R) (h : ∀ i, f i = 0) :
    total xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [total, h x, ih]; grind

theorem total_swap (xs : List T) (ys : List V) (f : T → V → R) :
    total xs (fun i => total ys (f i)) = total ys (fun j => total xs (fun i => f i j)) := by
  induction xs with
  | nil => exact (total_zero ys _ (fun _ => rfl)).symm
  | cons x xs ih => simp only [total, total_add, ih]

theorem total_perm {xs ys : List V} (perm : xs.Perm ys) (f : V → R) :
    total xs f = total ys f := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp only [total, ih]
  | swap => simp only [total]; grind
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem total_append (xs ys : List V) (f : V → R) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp only [List.nil_append, total]; grind
  | cons a xs ih => simp only [List.cons_append, total, ih]; grind

theorem total_map (xs : List T) (f : T → V) (g : V → R) :
    total (xs.map f) g = total xs (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, total, ih]

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem total_mono (xs : List T) {f g : T → R} (h : ∀ i, f i ≤ g i) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih => exact OrderedAdd.add_le_add (h x) ih

theorem total_nonneg (xs : List V) (p : V → R) (hp : ∀ v, 0 ≤ p v) :
    0 ≤ total xs p := by
  have g := total_mono xs hp
  rw [total_zero xs _ (fun _ => rfl)] at g
  exact g

theorem term_le_total (xs : List V) (p : V → R) (hp : ∀ v, 0 ≤ p v) (v : V) (mem : v ∈ xs) :
    p v ≤ total xs p := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    rw [total]
    rcases List.mem_cons.mp mem with h|h
    · have := total_nonneg xs p hp
      grind
    · have := ih h
      have := hp x
      grind

variable [DecidableLE R]

def mag (x : R) : R := if x ≤ 0 then -x else x
def cap (K q : R) : R := if q ≤ K*K then q else K*K

/-- An oriented test cut. In the graph application invCap is 1/c(δU). -/
structure Cut (V R : Type) where
  side : List V
  invCap : R

def Cut.eval (U : Cut V R) (d : V → R) : R := U.invCap * total U.side d

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
theorem eval_sum (U : Cut V R) (ts : List T) (d : T → V → R) :
    U.eval (fun v => total ts (fun t => d t v)) = total ts (fun t => U.eval (d t)) := by
  unfold Cut.eval
  rw [total_scale, total_swap ts U.side d]

/-- In (7) it suffices to have one witness test for each zero-sum demand.
    Its index may depend on the entire demand. -/
def Covers (vertices : List V) (target : Cut V R) (test : I → Cut V R) (K : R) : Prop :=
  ∀ b : V → R, total vertices b = 0 →
    ∃ i, mag (target.eval b) ≤ K * mag ((test i).eval b)

theorem one_round {K x q : R} (hK : 1 ≤ K)
    (h₁ : K * mag x ≤ q) (h₂ : mag x ≤ 1 + K) :
    K * mag x ≤ 2 * cap K q := by
  have k0 : 0 ≤ K := by grind
  have x0 : 0 ≤ mag x := by unfold mag; split <;> grind
  have nonneg := OrderedRing.mul_le_mul_of_nonneg_left x0 k0
  unfold cap
  split
  · grind
  · have hx := OrderedRing.mul_le_mul_of_nonneg_left h₂ k0
    have hk := OrderedRing.mul_le_mul_of_nonneg_left hK k0
    grind

theorem mag_total (ts : List T) (f : T → R) :
    mag (total ts f) ≤ total ts (fun t => mag (f t)) := by
  induction ts with
  | nil => simp only [total, mag]; split <;> grind
  | cons t ts ih =>
    have tri : ∀ a b : R, mag (a+b) ≤ mag a + mag b := by
      intro a b
      unfold mag
      split <;> split <;> split <;> grind
    have h := tri (f t) (total ts f)
    simp only [total]
    grind

/-- d t is the exceptional divergence for the fixed target coloring.
    budget is the bound on the SUM of capped scores for each test.
    The conclusion is uniform in K. -/
theorem exceptional (vertices : List V) (ts : List T)
    (target : Cut V R) (test : I → Cut V R) (K budget : R)
    (d : T → V → R) (Q : T → I → R)
    (hK : 1 ≤ K) (cover : Covers vertices target test K)
    (balanced : ∀ t, total vertices (d t) = 0)
    (first : ∀ t i, K * mag ((test i).eval (d t)) ≤ Q t i)
    (second : ∀ t i, mag ((test i).eval (d t)) ≤ 1 + K)
    (score : ∀ i, total ts (fun t => cap K (Q t i)) ≤ budget) :
    mag (total ts (fun t => target.eval (d t))) ≤ 2 * budget := by
  let b := fun v => total ts (fun t => d t v)
  have hb : total vertices b = 0 := by
    unfold b
    rw [← total_swap ts vertices d]
    exact total_zero ts _ balanced
  -- Only now, after the sum has been formed, choose a test.
  obtain ⟨i, hi⟩ := cover b hb
  unfold b at hi
  rw [eval_sum, eval_sum] at hi
  have tri := OrderedRing.mul_le_mul_of_nonneg_left
    (mag_total ts (fun t => (test i).eval (d t))) (show 0 ≤ K by grind)
  have estimates := total_mono ts (fun t => one_round hK (first t i) (second t i))
  rw [total_scale, total_scale] at estimates
  have bound := score i
  grind

/-- Truncate the ordinary load to zero above the threshold. -/
def ordinary (K x : R) : R := if x ≤ K then x else 0

/-- Avoid square roots. The tangent inequality at 17 suffices since 258 ≤ 17². -/
theorem tangent {K x : R} (hx : 0 ≤ x) :
    34 * ordinary K x ≤ cap K (x*x) + 289 := by
  unfold ordinary cap
  split
  next h =>
    have step₁ := OrderedRing.mul_le_mul_of_nonneg_left h hx
    have step₂ := OrderedRing.mul_le_mul_of_nonneg_right h (show 0 ≤ K by grind)
    have sq := OrderedRing.sq_nonneg (a := x - 17)
    split <;> grind
  next =>
    have sq := OrderedRing.sq_nonneg (a := x)
    have sq' := OrderedRing.sq_nonneg (a := K)
    split <;> grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
theorem total_const (ts : List T) (x : R) :
    total ts (fun _ => x) = x * total ts (fun _ => (1:R)) := by
  simpa only [Semiring.mul_one] using total_scale ts x (fun _ => (1:R))

theorem singleton (ts : List T) (K : R) (load : T → R)
    (pos : ∀ t, 0 ≤ load t)
    (cost : total ts (fun t => cap K (load t * load t)) ≤
      258 * total ts (fun _ => (1:R))) :
    total ts (fun t => ordinary K (load t)) ≤ 17 * total ts (fun _ => (1:R)) := by
  have h := total_mono ts (fun t => tangent (K := K) (pos t))
  rw [total_scale, total_add, total_const ts 289] at h
  have g := total_mono ts (fun (_ : T) => OrderedRing.zero_le_one (R := R))
  rw [total_zero ts _ (fun _ => rfl)] at g
  grind

/-- The edge list is the target boundary and weights are capacity shares.
    Pointwise estimates are stated for all indices, so use the types of
    boundary edges, rounds and tests as the respective index types. -/
theorem ordinary_sum (ts : List T) (edges : List E) (w : E → R) (K : R)
    (load : T → E → R) (hw : ∀ e, 0 ≤ w e) (sumw : total edges w = 1)
    (pos : ∀ t e, 0 ≤ load t e)
    (cost : ∀ e, total ts (fun t => cap K (load t e * load t e)) ≤
      258 * total ts (fun _ => (1:R))) :
    total ts (fun t => total edges (fun e => w e * ordinary K (load t e))) ≤
    17 * total ts (fun _ => (1:R)) := by
  rw [total_swap ts edges (fun t e => w e * ordinary K (load t e))]
  let B := 17 * total ts (fun _ => (1:R))
  have h : ∀ e, total ts (fun t => w e * ordinary K (load t e)) ≤ B * w e := by
    intro e
    rw [total_scale, CommRing.mul_comm B]
    exact OrderedRing.mul_le_mul_of_nonneg_left
      (singleton ts K (fun t => load t e) (fun t => pos t e) (cost e)) (hw e)
  have g := total_mono edges h
  rw [total_scale, sumw, Semiring.mul_one] at g
  exact g

/--
  Conditional approximation bound, for an arbitrary competing cut.

  In the application H is the final incumbent expansion, A = 3√(log(2n)),
  phi is the competing cut's expansion, and the round list ts is nonempty.
  The escape hypothesis is the cut outflow inequality multiplied through by
  16 A phi, since b(S)/(8 c(δS)) = H/(16 A phi). The ordinary part is
  bounded by capacity-weighted ordinary loads. The exceptional part is signed.
  Neither the existence of walks satisfying these hypotheses, the probability
  of successful sketches, nor the work bound is established in this file.
-/
theorem certificate
    (vertices : List V) (ts : List T) (edges : List E)
    (target : Cut V R) (test : I → Cut V R) (K H A phi : R)
    (w : E → R) (load : T → E → R) (d : T → V → R) (Q : T → I → R)
    (rounds : 0 < total ts (fun _ => (1:R)))
    (hK : 1 ≤ K) (scale : 0 ≤ 16 * A * phi)
    (cover : Covers vertices target test K)
    (balanced : ∀ t, total vertices (d t) = 0)
    (first : ∀ t i, K * mag ((test i).eval (d t)) ≤ Q t i)
    (second : ∀ t i, mag ((test i).eval (d t)) ≤ 1 + K)
    (score : ∀ i, total ts (fun t => cap K (Q t i)) ≤ 258 * total ts (fun _ => (1:R)))
    (hw : ∀ e, 0 ≤ w e) (sumw : total edges w = 1)
    (pos : ∀ t e, 0 ≤ load t e)
    (cost : ∀ e, total ts (fun t => cap K (load t e * load t e)) ≤
      258 * total ts (fun _ => (1:R)))
    (escape : ∀ t, H ≤ 16 * A * phi *
      (total edges (fun e => w e * ordinary K (load t e)) + target.eval (d t))) :
    H ≤ 8528 * A * phi := by
  have exc := exceptional vertices ts target test K _ d Q hK cover balanced first second score
  have ord := ordinary_sum ts edges w K load hw sumw pos cost
  have bound : total ts (fun t => total edges (fun e => w e * ordinary K (load t e))) +
        total ts (fun t => target.eval (d t)) ≤ 533 * total ts (fun _ => (1:R)) := by
    unfold mag at exc
    split at exc <;> grind
  have sumEsc := total_mono ts escape
  rw [total_const ts H, total_scale, total_add] at sumEsc
  have upper := OrderedRing.mul_le_mul_of_nonneg_left bound scale
  by_cases good : H ≤ 8528 * A * phi
  · exact good
  · have bad := OrderedRing.mul_lt_mul_of_pos_right (show 8528 * A * phi < H by grind) rounds
    grind

end UniformCut.CutCertificate
