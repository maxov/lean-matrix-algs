/-
  Uniform sparsest cut, lecture pp. 17 and 23. The only graph primitive
  assumed here is a family of tests with a simultaneous routing guarantee
  for scalar zero-sum demands. No weighted multicommodity guarantee is needed.
-/
import Applications.Cut.Uniform.Rounding.Theory.Clipping
namespace UniformCut.Routing
open Std Lean.Grind CutCertificate Sides
variable {R V I E : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

/-- Normalized test inequality for a demand whose tests are at most one.
    The argument below upgrades it to a homogeneous comparison. -/
def UnitBound (vs : List V) (target : Cut V R) (test : I → Cut V R) (K : R) : Prop :=
  ∀ d : V → R, total vs d = 0 →
    (∀ i, mag ((test i).eval d) ≤ 1) → mag (target.eval d) ≤ K

theorem scale_eval (U : Cut V R) (d : V → R) {s : R} (hs : 0 < s) :
    mag (U.eval (fun v => s * d v)) = s * mag (U.eval d) := by
  have e : U.eval (fun v => s * d v) = s * U.eval d := by
    unfold Cut.eval
    rw [total_scale]
    grind
  rw [e, Current.mag_mul, show mag s = s by unfold mag; split <;> grind]

/-- For a zero maximum test score, scale by a factor depending on the
    target. This avoids requiring singleton vertices in the test family. -/
theorem homogeneous {vs : List V} {target : Cut V R} {test : I → Cut V R} {K : R}
    (is : List I) (ne : is ≠ []) (allI : ∀ i, i ∈ is)
    (hK : 0 ≤ K) (unit : UnitBound vs target test K) :
    Covers vs target test K := by
  intro d zero
  let M := fun i => mag ((test i).eval d)
  obtain ⟨i, _, least⟩ := Start.minimum is (fun j => -M j) ne
  have top : ∀ j, M j ≤ M i := by
    intro j
    have h := least j (allI j)
    grind
  have scaled (a : R) (ha : 0 < a) (ub : M i ≤ a) :
      mag (target.eval d) ≤ K * a := by
    let x := fun v => a⁻¹ * d v
    have pa := Field.IsOrdered.inv_pos_iff.mpr ha
    have hx : total vs x = 0 := by
      unfold x
      rw [total_scale, zero, Semiring.mul_zero]
    have checks (j : I) : mag ((test j).eval x) ≤ 1 := by
      unfold x
      rw [scale_eval _ d pa]
      have le := OrderedRing.mul_le_mul_of_nonneg_left
        (le_trans (top j) ub) (Preorder.le_of_lt pa)
      rw [Field.inv_mul_cancel (Preorder.ne_of_gt ha)] at le
      exact le
    have h := unit x hx checks
    unfold x at h
    rw [scale_eval _ d pa] at h
    have res := OrderedRing.mul_le_mul_of_nonneg_left h (Preorder.le_of_lt ha)
    rw [← Semiring.mul_assoc, Field.mul_inv_cancel (Preorder.ne_of_gt ha), Semiring.one_mul,
        CommRing.mul_comm a K] at res
    exact res
  refine ⟨i, ?_⟩
  change mag (target.eval d) ≤ K * M i
  by_cases hp : 0 < M i
  · exact scaled (M i) hp (le_refl _)
  have mz : M i = 0 := by
    have q : 0 ≤ M i := Current.mag_nonneg _
    grind
  rw [mz, Semiring.mul_zero]
  by_cases desired : mag (target.eval d) ≤ 0
  · exact desired
  have pos := LinearOrder.lt_of_not_le desired
  have kp : 0 < K+1 := by grind
  let a := mag (target.eval d) * (K+1)⁻¹
  have ha : 0 < a := OrderedRing.mul_pos pos (Field.IsOrdered.inv_pos_iff.mpr kp)
  have eq : a * (K+1) = mag (target.eval d) := by
    unfold a
    rw [Semiring.mul_assoc, Field.inv_mul_cancel (Preorder.ne_of_gt kp), Semiring.mul_one]
  have contra := scaled a ha (by rw [mz]; exact Preorder.le_of_lt ha)
  grind

variable [DecidableEq V] {vs : List V} {es : List E} {src dst : E → V} {u v : E → R}
  {K : R} {test : I → Side R vs}

/-- The scalar congestion-approximator promise in unnormalized units. -/
def Routes (vs : List V) (es : List E) (u : E → R) (src dst : E → V)
    (test : I → Side R vs) (K : R) : Prop :=
  ∀ d : V → R, total vs d = 0 →
    (∀ i, mag (total (test i).val d) ≤ cost es u src dst (test i).val) →
    ∃ j : E → R, Current.divergence es src dst j = d ∧
      ∀ e, mag (j e) ≤ K * u e

theorem demand_eq (g : Graph vs es src dst) (conn : Network.Connected es src dst)
    (hu : ∀ e, 0 < u e) (S : Side R vs) (d : V → R) :
    cost es u src dst S.val * mag ((Start.cut vs es u src dst S).eval d) =
      mag (total S.val d) := by
  let C := cost es u src dst S.val
  have pc : 0 < C := cost_pos g conn hu S
  have inv : mag C⁻¹ = C⁻¹ := by
    have := Field.IsOrdered.inv_pos_iff.mpr pc
    unfold mag
    split <;> grind
  change C * mag (C⁻¹ * total S.val d) = _
  rw [Current.mag_mul, inv, ← Semiring.mul_assoc,
    Field.mul_inv_cancel (Preorder.ne_of_gt pc), Semiring.one_mul]

/-- Route every admissible demand, then sum the divergence across a target. -/
theorem covers (g : Graph vs es src dst) (conn : Network.Connected es src dst)
    (hu : ∀ e, 0 < u e) (is : List I) (ne : is ≠ []) (allI : ∀ i, i ∈ is)
    (hK : 0 ≤ K) (route : Routes vs es u src dst test K) (S : Side R vs) :
    Covers vs (Start.cut vs es u src dst S) (fun i => Start.cut vs es u src dst (test i)) K := by
  apply homogeneous is ne allI hK
  intro d hz checks
  have small (i : I) : mag (total (test i).val d) ≤ cost es u src dst (test i).val := by
    have t := OrderedRing.mul_le_mul_of_nonneg_left (checks i)
      (Preorder.le_of_lt (cost_pos g conn hu (test i)))
    rw [demand_eq g conn hu (test i) d, Semiring.mul_one] at t
    exact t
  obtain ⟨j, eq, congestion⟩ := route d hz small
  have law := Current.concrete_law es (Start.cut vs es u src dst S) u src dst
    (fun e => Preorder.le_of_lt (hu e)) (Start.normal g conn hu S)
  have h := law.bound j (fun _ => K) (fun e => by rw [CommRing.mul_comm]; exact congestion e)
  rw [eq] at h
  have uniform : ∀ f : E → R, total es (fun e => f e * K) = K * total es f := by
    intro f
    rw [← total_scale]
    exact congrArg (total es) (funext (fun e => CommRing.mul_comm (f e) K))
  rw [uniform, law.unit, Semiring.mul_one] at h
  exact h

/-- An edgewise comparison passes to all boundary capacities by summation. -/
theorem compare_cost {α β : R} (edge : ∀ e, α * u e ≤ β * v e)
    (es : List E) (src dst : E → V) (xs : List V) :
    α * cost es u src dst xs ≤ β * cost es v src dst xs := by
  unfold cost Current.capacity
  rw [← total_scale, ← total_scale]
  apply total_mono
  intro e
  have h := OrderedRing.mul_le_mul_of_nonneg_left (edge e)
    (Current.mag_nonneg (Current.incidence src dst xs e))
  change α * (mag (Current.incidence src dst xs e) * u e) ≤
    β * (mag (Current.incidence src dst xs e) * v e)
  grind

/-- Normalized imbalance is contravariant in the edge capacities. -/
theorem compare_eval (g : Graph vs es src dst) (conn : Network.Connected es src dst)
    (hu : ∀ e, 0 < u e) (hv : ∀ e, 0 < v e)
    {α β : R} (edge : ∀ e, α * u e ≤ β * v e) (S : Side R vs) (d : V → R) :
    α * mag ((Start.cut vs es v src dst S).eval d) ≤
      β * mag ((Start.cut vs es u src dst S).eval d) := by
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (cost_pos g conn hu S)).mp
  have bound := OrderedRing.mul_le_mul_of_nonneg_right (compare_cost edge es src dst S.val)
    (Current.mag_nonneg ((Start.cut vs es v src dst S).eval d))
  rw [Semiring.mul_assoc β, demand_eq g conn hv S d, ← demand_eq g conn hu S d] at bound
  grind

/-- The transfer is uniform over all competitors and all balanced demands.
    Capacities v can be the integer round-up of γu. Only the two
    pointwise comparisons are used, so arbitrary positive scalings work. -/
theorem transfer (g : Graph vs es src dst) (conn : Network.Connected es src dst)
    (hu : ∀ e, 0 < u e) {γ : R} (hγ : 0 < γ)
    (lo : ∀ e, γ * u e ≤ v e) (hi : ∀ e, v e ≤ 2 * γ * u e)
    (hK : 0 ≤ K)
    (cov : ∀ S : Side R vs, Covers vs (Start.cut vs es v src dst S)
      (fun i => Start.cut vs es v src dst (test i)) K) (S : Side R vs) :
    Covers vs (Start.cut vs es u src dst S)
      (fun i => Start.cut vs es u src dst (test i)) (2*K) := by
  have hv : ∀ e, 0 < v e := fun e =>
    Preorder.lt_of_lt_of_le (OrderedRing.mul_pos hγ (hu e)) (lo e)
  intro d zero
  obtain ⟨i, h⟩ := cov S d zero
  have up := compare_eval g conn hv hu (α := 1) (β := 2*γ)
    (fun e => by rw [Semiring.one_mul]; exact hi e) S d
  have low := compare_eval g conn hu hv (α := γ) (β := 1)
    (fun e => by rw [Semiring.one_mul]; exact lo e) (test i) d
  have middle := OrderedRing.mul_le_mul_of_nonneg_left h (show 0 ≤ 2*γ by grind)
  have bottom := OrderedRing.mul_le_mul_of_nonneg_left low (show 0 ≤ 2*K by grind)
  refine ⟨i, ?_⟩
  grind

/-- Direct interface to the approximation theorem. Run the routing
    construction on rounded v, then use the original u in all other steps. -/
theorem rounded (g : Graph vs es src dst) (conn : Network.Connected es src dst)
    (hu : ∀ e, 0 < u e) {γ : R} (hγ : 0 < γ)
    (lo : ∀ e, γ * u e ≤ v e) (hi : ∀ e, v e ≤ 2 * γ * u e)
    (is : List I) (ne : is ≠ []) (allI : ∀ i, i ∈ is)
    (hK : 0 ≤ K) (route : Routes vs es v src dst test K) :
    ∀ S : Side R vs, Covers vs (Start.cut vs es u src dst S)
      (fun i => Start.cut vs es u src dst (test i)) (2*K) := by
  have hv : ∀ e, 0 < v e := fun e =>
    Preorder.lt_of_lt_of_le (OrderedRing.mul_pos hγ (hu e)) (lo e)
  exact transfer g conn hu hγ lo hi hK (covers g conn hv is ne allI hK route)

/-- A finite specification of the ceiling on [1,M]. This recursive witness
    shows existence over the ordered scalar field, with no Archimedean axiom.
    The time to compute it by downward search is not part of the work claim. -/
def roundUp (x : R) : Nat → Nat
  | 0 => 0
  | m+1 => if x ≤ Rates.natR m then roundUp x m else m+1

omit [DecidableEq V] in
theorem round_spec {x : R} (M : Nat) (lo : 1 ≤ x) (hi : x ≤ Rates.natR M) :
    1 ≤ roundUp x M ∧ roundUp x M ≤ M ∧ x ≤ Rates.natR (roundUp x M) ∧
    Rates.natR (roundUp x M) < x+1 := by
  induction M with
  | zero =>
    rw [Rates.natR_zero] at hi
    grind
  | succ m ih =>
    rw [roundUp]
    split
    next h =>
      obtain ⟨one, top, lower, upper⟩ := ih h
      exact ⟨one, Nat.le_succ_of_le top, lower, upper⟩
    next h =>
      refine ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.le_refl _, hi, ?_⟩
      rw [Rates.natR_succ]
      grind

/-- Instantiate the comparison for integer round-up after rescaling.
    M bounds the largest scaled edge. -/
theorem integral (g : Graph vs es src dst) (conn : Network.Connected es src dst)
    (hu : ∀ e, 0 < u e) {γ : R} (hγ : 0 < γ) (M : Nat)
    (lo : ∀ e, 1 ≤ γ * u e) (hi : ∀ e, γ * u e ≤ Rates.natR M)
    (is : List I) (ne : is ≠ []) (allI : ∀ i, i ∈ is)
    (hK : 0 ≤ K)
    (route : Routes vs es (fun e => Rates.natR (roundUp (γ*u e) M)) src dst test K) :
    ∀ S : Side R vs, Covers vs (Start.cut vs es u src dst S)
      (fun i => Start.cut vs es u src dst (test i)) (2*K) := by
  have roundedEdge (e : E) := round_spec M (lo e) (hi e)
  refine rounded g conn hu hγ (fun e => (roundedEdge e).2.2.1) ?_ is ne allI hK route
  intro e
  have one := lo e
  have upper := (roundedEdge e).2.2.2
  grind

def limit (vs : List V) (es : List E) : Nat := 2 * es.length * vs.length ^ 6

omit [DecidableLE R] [DecidableEq V] [OrderedRing R] [LE R] [LT R]
  [LawfulOrderLT R] [IsLinearOrder R] in
private theorem cast_count (xs : List V) : Rates.natR xs.length = count R xs := by
  unfold count
  induction xs with
  | nil => exact Rates.natR_zero
  | cons x xs ih =>
    rw [List.length_cons, Rates.natR_succ, ih, total]
    grind

omit [DecidableLE R] [DecidableEq V] [OrderedRing R] [LE R] [LT R]
  [LawfulOrderLT R] [IsLinearOrder R] in
theorem limit_value (vs : List V) (es : List E) :
    Rates.natR (limit vs es) = 2 * count R es * (count R vs)^6 := by
  have two : (Rates.natR 2 : R) = 2 := by
    change Rates.natR ((0+1)+1) = (2:R)
    rw [Rates.natR_succ, Rates.natR_succ, Rates.natR_zero]
    grind
  have mul (x y : Nat) : (Rates.natR (x*y) : R) = Rates.natR x * Rates.natR y :=
    Semiring.natCast_mul _ _
  have pow : (Rates.natR (vs.length ^ 6) : R) = (Rates.natR vs.length)^6 :=
    Semiring.natCast_pow _ _
  rw [limit, mul, mul, pow, two, cast_count, cast_count]

variable {t : R} {F : Side R vs}

/-- The scaled clipped capacities lie in [1, 2 m n⁶]. -/
theorem clipped_range (cert : Clipping.Certificate vs es src dst u t F) (e : E) :
    1 ≤ (Clipping.floor vs t)⁻¹ * Clipping.clip vs es t u e ∧
    (Clipping.floor vs t)⁻¹ * Clipping.clip vs es t u e ≤ Rates.natR (limit vs es) := by
  have fp := (Clipping.endpoints cert).1
  have inv := Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr fp)
  have lo := OrderedRing.mul_le_mul_of_nonneg_left (Clipping.range cert e).1 inv
  rw [Field.inv_mul_cancel (Preorder.ne_of_gt fp)] at lo
  have hi := OrderedRing.mul_le_mul_of_nonneg_left (Clipping.range cert e).2 inv
  have b : Clipping.ceiling vs es t = Clipping.floor vs t * Rates.natR (limit vs es) := by
    have np : (0:R) < (count R vs)^5 := by
      have := Clipping.one_pow (Clipping.vertices F) 5
      grind
    rw [limit_value, Clipping.ceiling, Clipping.floor]
    have e1 : (count R vs)^6 = (count R vs)^5 * count R vs := Semiring.pow_succ _ _
    rw [e1]
    have eq := Field.inv_mul_cancel (Preorder.ne_of_gt np)
    grind
  rw [b, ← Semiring.mul_assoc, Field.inv_mul_cancel (Preorder.ne_of_gt fp),
    Semiring.one_mul] at hi
  exact ⟨lo, hi⟩

/-- A routing oracle on these bounded integers suffices for the clipped game. -/
def integerCapacity (vs : List V) (es : List E) (t : R) (u : E → R) (e : E) : Nat :=
  roundUp ((Clipping.floor vs t)⁻¹ * Clipping.clip vs es t u e) (limit vs es)

theorem integer_range (cert : Clipping.Certificate vs es src dst u t F) (e : E) :
    1 ≤ integerCapacity vs es t u e ∧ integerCapacity vs es t u e ≤ limit vs es := by
  have h := round_spec (limit vs es) (clipped_range cert e).1 (clipped_range cert e).2
  exact ⟨h.1,h.2.1⟩

theorem clipped (g : Graph vs es src dst) (conn : Network.Connected es src dst)
    (cert : Clipping.Certificate vs es src dst u t F)
    (is : List I) (ne : is ≠ []) (allI : ∀ i, i ∈ is)
    (hK : 0 ≤ K)
    (route : Routes vs es (fun e => Rates.natR (integerCapacity vs es t u e)) src dst test K) :
    ∀ S : Side R vs, Covers vs (Start.cut vs es (Clipping.clip vs es t u) src dst S)
      (fun i => Start.cut vs es (Clipping.clip vs es t u) src dst (test i)) (2*K) :=
  integral g conn (Clipping.positive cert)
    (Field.IsOrdered.inv_pos_iff.mpr (Clipping.endpoints cert).1) (limit vs es)
    (fun e => (clipped_range cert e).1) (fun e => (clipped_range cert e).2)
    is ne allI hK route

end UniformCut.Routing
