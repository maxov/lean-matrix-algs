/-
  Two-weight sweep estimate, lecture pp. 10–12.
  This proof completes a square against the target slope A before summing.
  Thus no theorem about real square roots or integrals is needed.
-/
import AlgorithmMath.UniformCut.Cut.Certificate
namespace UniformCut.Ground
open Std Lean.Grind CutCertificate

section Estimate
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {V E : Type}

/-- With u = a²/p and v = b²/q, multiply by p q to clear the denominators. -/
theorem cross {p q a b u v : R} (hp : 0 < p) (hq : 0 < q)
    (hu : p * u = a * a) (hv : q * v = b * b) :
    2 * a * b ≤ q * u + p * v := by
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (OrderedRing.mul_pos hp hq)).mp
  have sq := OrderedRing.sq_nonneg (a := q * a - p * b)
  have id : p*q*(q*u + p*v) - p*q*(2*a*b) = (q*a - p*b)^2 := by grind
  rw [← OrderedAdd.sub_nonneg_iff, id]; exact sq

/-- Local ground state inequality, using only the signed endpoint values. -/
theorem ground_edge {p q a b u v : R} (hp : 0 < p) (hq : 0 < q)
    (hu : p * u = a * a) (hv : q * v = b * b) :
    (p-q)*(u-v) ≤ (a-b)*(a-b) := by
  have hx := cross hp hq hu hv
  grind

variable [DecidableLE R]
omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [LT R] in
theorem mag_square (a : R) : mag a * mag a = a * a := by
  unfold mag
  split <;> grind

/-- The same nonnegative square controls the unsigned endpoint sum. -/
theorem end_sum {p q a b u v : R} (hp : 0 < p) (hq : 0 < q)
    (hu : p * u = a * a) (hv : q * v = b * b) :
    (mag a + mag b)*(mag a + mag b) ≤ (p+q)*(u+v) := by
  have ua := mag_square a
  have vb := mag_square b
  have hx := cross hp hq (hu.trans ua.symm) (hv.trans vb.symm)
  grind

omit [DecidableLE R] in
theorem young {A w d c s k r : R} (hw : 0 < w) (hk : 0 ≤ k)
    (hcoef : c*c = k*w) (hend : s*s ≤ r) :
    (2*A)*(c*d*s) ≤ (A*A)*(w*(d*d)) + k*r := by
  have hk' := OrderedRing.mul_le_mul_of_nonneg_left hend hk
  have sq := OrderedRing.sq_nonneg (a := A*w*d - c*s)
  have id : w*((A*A)*(w*(d*d)) + k*(s*s)) - w*((2*A)*(c*d*s)) =
      (A*w*d - c*s)^2 := by grind
  have aux : (2*A)*(c*d*s) ≤ (A*A)*(w*(d*d)) + k*(s*s) := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hw).mp
    rw [← OrderedAdd.sub_nonneg_iff, id]; exact sq
  grind

/-- A weighted edge estimate. Capacity matching removes the division by the rate. -/
theorem estimate {p q a b u v A w c ell lam : R} (hw : 0 < w)
    (hp : 0 < p) (hq : 0 < q) (hu : p * u = a * a) (hv : q * v = b * b)
    (match_rate : c*c*(p+q) = ell*lam*w) :
    (2*A)*(c*mag (a-b)*(mag a + mag b)) ≤
      (A*A)*(w*((a-b)*(a-b))) + ell*(lam*(u+v)) := by
  have hi := Field.mul_inv_cancel (Preorder.ne_of_gt hw)
  have hk : 0 ≤ c*c*w⁻¹ :=
    OrderedRing.mul_nonneg (by have sq := OrderedRing.sq_nonneg (a := c); grind)
      (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hw))
  have hb : c*c = (c*c*w⁻¹)*w := by grind
  have h := young (A := A) (d := mag (a-b)) hw hk hb (end_sum hp hq hu hv)
  have id : c*c*w⁻¹*((p+q)*(u+v)) = ell*(lam*(u+v)) := by
    calc
      _ = (c*c*(p+q))*w⁻¹*(u+v) := by grind
      _ = _ := by rw [match_rate]; grind
  rw [mag_square, id] at h
  exact h

/-- The two incidence summation identities defining the endpoint prices and
    the divergence identity β = h + L_w h. These are convenient in weak form,
    valid for every test potential x. -/
structure Incidence (vs : List V) (es : List E) (src dst : E → V)
    (w lam : E → R) (h alpha beta : V → R) : Prop where
  price : ∀ x : V → R, total es (fun e => lam e * (x (src e) + x (dst e))) =
    2 * total vs (fun i => alpha i * x i)
  balance : ∀ x : V → R, total vs (fun i => beta i * x i) =
    total vs (fun i => h i * x i) +
    total es (fun e => w e * (h (src e) - h (dst e)) * (x (src e) - x (dst e)))

omit [DecidableLE R] in
theorem ground (vs : List V) (es : List E) (src dst : E → V)
    (w lam : E → R) (h t alpha beta x : V → R)
    (inc : Incidence vs es src dst w lam h alpha beta)
    (hw : ∀ e, 0 < w e) (hh : ∀ i, 0 < h i)
    (hx : ∀ i, h i * x i = t i * t i) :
    total vs (fun i => beta i * x i) ≤ total vs (fun i => t i * t i) +
      total es (fun e => w e * ((t (src e) - t (dst e)) * (t (src e) - t (dst e)))) := by
  have edge (e : E) := OrderedRing.mul_le_mul_of_nonneg_left
    (ground_edge (hh (src e)) (hh (dst e)) (hx (src e)) (hx (dst e)))
    (Preorder.le_of_lt (hw e))
  have step (e : E) :
      w e * (h (src e) - h (dst e)) * (x (src e) - x (dst e)) ≤
      w e * ((t (src e) - t (dst e)) * (t (src e) - t (dst e))) := by
    rw [Semiring.mul_assoc]
    exact edge e
  rw [inc.balance x, funext hx]
  exact OrderedAdd.add_le_add (Std.le_refl _) (total_mono es step)

omit [DecidableLE R] in
theorem combine {E₂ N M F A ell : R}
    (hA : 0 < A) (hell : 0 ≤ ell) (hcost : 8*ell ≤ A*A)
    (hN : 0 ≤ N) (energy : E₂ ≤ N) (endpoints : F ≤ 4*(N+E₂))
    (hbound : (2*A)*M ≤ (A*A)*E₂ + ell*F) :
    M ≤ A*N := by
  have g : F ≤ 8*N := by grind
  have fa := OrderedRing.mul_le_mul_of_nonneg_left g hell
  have cap := OrderedRing.mul_le_mul_of_nonneg_right hcost hN
  have ea := OrderedRing.mul_le_mul_of_nonneg_left energy
    (OrderedRing.mul_nonneg (Preorder.le_of_lt hA) (Preorder.le_of_lt hA))
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hA).mp
  grind

/-- Final two-weight sweep bound. The variable t has already been centered at
    a median. Only its small energy is needed here, not the median property. -/
theorem bound (vs : List V) (es : List E) (src dst : E → V)
    (c w lam : E → R) (h t alpha beta : V → R) (A ell : R)
    (inc : Incidence vs es src dst w lam h alpha beta)
    (hw : ∀ e, 0 < w e) (hh : ∀ i, 0 < h i)
    (hrate : ∀ e, c e * c e * (h (src e) + h (dst e)) = ell * lam e * w e)
    (hdom : ∀ i, alpha i ≤ 2 * beta i)
    (hA : 0 < A) (hell : 0 ≤ ell) (hcost : 8*ell ≤ A*A)
    (energy : total es (fun e => w e * ((t (src e) - t (dst e)) * (t (src e) - t (dst e)))) ≤
      total vs (fun i => t i * t i)) :
    total es (fun e => c e * mag (t (src e) - t (dst e)) * (mag (t (src e)) + mag (t (dst e)))) ≤
      A * total vs (fun i => t i * t i) := by
  let x := fun i => t i * t i * (h i)⁻¹
  have sq (i : V) : 0 ≤ t i * t i := by
    have := OrderedRing.sq_nonneg (a := t i)
    grind
  have hx (i : V) : h i * x i = t i * t i := by
    have := Field.mul_inv_cancel (Preorder.ne_of_gt (hh i))
    unfold x
    grind
  have x0 (i : V) : 0 ≤ x i :=
    OrderedRing.mul_nonneg (sq i) (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr (hh i)))
  have hN := total_mono vs sq
  rw [total_zero vs _ (fun _ => rfl)] at hN
  have hb := ground vs es src dst w lam h t alpha beta x inc hw hh hx
  have dom (i : V) : alpha i * x i ≤ 2 * (beta i * x i) := by
    rw [← Semiring.mul_assoc 2 (beta i) (x i)]
    exact OrderedRing.mul_le_mul_of_nonneg_right (hdom i) (x0 i)
  have ha := total_mono vs dom
  rw [total_scale] at ha
  have step (e : E) := estimate (A := A) (hw e) (hh (src e)) (hh (dst e))
    (hx (src e)) (hx (dst e)) (hrate e)
  have hm := total_mono es step
  rw [total_scale, total_add, total_scale, total_scale, inc.price x] at hm
  exact combine hA hell hcost hN energy (by grind) hm

omit [DecidableLE R] in
theorem centered_norm (vs : List V) (f : V → R) (m : R) (center : total vs f = 0) :
    total vs (fun i => f i * f i) ≤ total vs (fun i => (f i - m)*(f i - m)) := by
  have eq : (fun i => (f i - m)*(f i - m)) =
      (fun i => f i * f i + ((-2 * m) * f i + m*m)) := by
    funext i
    grind
  have pos : 0 ≤ m*m := by
    have := OrderedRing.sq_nonneg (a := m)
    grind
  have aux := total_mono vs (fun _ => pos)
  rw [total_zero vs _ (fun _ => rfl)] at aux
  rw [eq, total_add, total_add, total_scale, center]
  grind

omit [DecidableLE R] in
theorem shifted_energy (vs : List V) (es : List E) (src dst : E → V)
    (w : E → R) (f : V → R) (m : R) (center : total vs f = 0)
    (energy : total es (fun e => w e * ((f (src e) - f (dst e)) * (f (src e) - f (dst e)))) ≤
      total vs (fun i => f i * f i)) :
    total es (fun e => w e * (((f (src e)-m) - (f (dst e)-m)) *
      ((f (src e)-m) - (f (dst e)-m)))) ≤
      total vs (fun i => (f i - m)*(f i - m)) := by
  have shift : ∀ a b : R, a - m - (b - m) = a - b := by intros; grind
  simp only [shift]
  exact Std.IsPreorder.le_trans _ _ _ energy (centered_norm vs f m center)

end Estimate

/-! ### Constructing the incidence identities from an edge list

Each edge occurs once in the list. The symmetric adjacency matrix adds its
weight to two ordered pairs. Parallel edges simply add, and a loop contributes
twice to its vertex degree and zero to the Laplacian.
-/
section Matrix

variable {R V E : Type} [Field R] [DecidableEq V]

def delta (i j : V) : R := if i = j then 1 else 0

def adj (es : List E) (src dst : E → V) (w : E → R) (i j : V) : R :=
  total es (fun e => w e * (delta i (src e) * delta j (dst e) +
    delta i (dst e) * delta j (src e)))

theorem adj_sym (es : List E) (src dst : E → V) (w : E → R) (i j : V) :
    adj es src dst w i j = adj es src dst w j i := by
  apply congrArg (total es)
  funext e
  grind

omit [DecidableEq V] in
private theorem total_mul (xs : List V) (f : V → R) (a : R) :
    total xs (fun i => f i * a) = total xs f * a := by
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih => simp only [total, ih]; grind

private theorem delta_sum (vs : List V) (a : V) (f : V → R) (nodup : vs.Nodup) :
    total vs (fun i => delta i a * f i) = if a ∈ vs then f a else 0 := by
  induction vs with
  | nil => simp [total]
  | cons i vs ih =>
    obtain ⟨hi, hvs⟩ := List.nodup_cons.mp nodup
    rw [total, ih hvs]
    by_cases he : i = a
    · subst i
      simp [delta, hi, Semiring.one_mul, Semiring.add_zero]
    · have ha := Ne.symm he
      simp [delta, he, ha, Semiring.zero_mul]; grind

theorem eval_delta (vs : List V) (a : V) (f : V → R)
    (nodup : vs.Nodup) (allV : ∀ i, i ∈ vs) :
    total vs (fun i => delta i a * f i) = f a := by
  rw [delta_sum _ _ _ nodup, ite_eq_left (allV a)]

theorem adj_sum (vs : List V) (es : List E) (src dst : E → V)
    (w : E → R) (f : V → V → R) (nodup : vs.Nodup) (allV : ∀ i, i ∈ vs) :
    total vs (fun i => total vs (fun j => adj es src dst w i j * f i j)) =
    total es (fun e => w e * (f (src e) (dst e) + f (dst e) (src e))) := by
  let g := fun i j e => w e * (delta i (src e) * (delta j (dst e) * f i j) +
    delta i (dst e) * (delta j (src e) * f i j))
  have pair (i j : V) : adj es src dst w i j * f i j = total es (g i j) := by
    unfold adj
    rw [← total_mul]
    apply congrArg (total es)
    funext e
    unfold g
    grind
  have row (i : V) : total vs (fun j => adj es src dst w i j * f i j) =
      total es (fun e => total vs (fun j => g i j e)) := by
    simp only [pair]
    exact total_swap vs es (g i)
  simp only [row]
  rw [total_swap vs es (fun i e => total vs (fun j => g i j e))]
  apply congrArg (total es)
  funext e
  unfold g
  simp only [total_scale, total_add, eval_delta vs _ _ nodup allV]

/-- Green's identity with a single copy of each undirected edge. -/
theorem green (vs : List V) (es : List E) (src dst : E → V)
    (w : E → R) (h x : V → R) (nodup : vs.Nodup) (allV : ∀ i, i ∈ vs) :
    total vs (fun i => total vs (fun j => adj es src dst w i j * (h i - h j)) * x i) =
    total es (fun e => w e * (h (src e) - h (dst e)) * (x (src e) - x (dst e))) := by
  have row (i : V) :
      total vs (fun j => adj es src dst w i j * (h i - h j)) * x i =
      total vs (fun j => adj es src dst w i j * ((h i - h j) * x i)) := by
    rw [← total_mul]
    simp only [Semiring.mul_assoc]
  simp only [row]
  rw [adj_sum vs es src dst w (fun i j => (h i - h j) * x i) nodup allV]
  apply congrArg (total es)
  funext e
  grind

/-- The price and divergence identities follow from the definitions of
    degree and graph Laplacian. The latter is literally Rates.lap. -/
theorem incidence_of_adj (vs : List V) (es : List E) (src dst : E → V)
    (w lam : E → R) (h alpha beta : V → R)
    (nodup : vs.Nodup) (allV : ∀ i, i ∈ vs)
    (price : ∀ i, total vs (adj es src dst lam i) = 2 * alpha i)
    (balance : ∀ i, beta i = h i + total vs
      (fun j => adj es src dst w i j * (h i - h j))) :
    Incidence vs es src dst w lam h alpha beta := by
  constructor
  · intro x
    rw [← adj_sum vs es src dst lam (fun i _ => x i) nodup allV, ← total_scale]
    apply congrArg (total vs)
    funext i
    rw [total_mul, price, Semiring.mul_assoc]
  · intro x
    have per_vertex (i : V) : beta i * x i = h i * x i +
        total vs (fun j => adj es src dst w i j * (h i - h j)) * x i := by
      rw [balance i]
      grind
    simp only [per_vertex, total_add, green vs es src dst w h x nodup allV]

end Matrix

end UniformCut.Ground
