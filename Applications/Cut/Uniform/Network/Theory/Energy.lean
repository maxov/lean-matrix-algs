/-
  From endpoint entropy to a price-weighted squared load bound.
  Vertices have a duplicate-free enumeration. The edge list counts each
  undirected edge once and can contain distinct parallel edges. Row weights
  and neighbours are computed from that list, so the proof counts both ends.
-/
import Applications.Cut.Uniform.Network.Theory.Ground
import Applications.Cut.Uniform.Routing.Theory.Entropy

namespace UniformCut.Energy
open Std Lean.Grind CutCertificate CutEntropy

variable {R V E : Type} [Field R] [DecidableEq V]

def rowWeight (src dst : E → V) (w : E → R) (i : V) (e : E) : R :=
  if src e = i then w e else if dst e = i then w e else 0

def other (src dst : E → V) (i : V) (e : E) : V :=
  if src e = i then dst e else if dst e = i then src e else i

/-- A rate-weighted edge TV is set to zero on a nonincident row. -/
def radius (src dst : E → V) (tv : E → R) (i : V) (e : E) : R :=
  rowWeight src dst tv i e

private theorem total_indicator (vs : List V) (nd : vs.Nodup) (a : V) (mem : a ∈ vs)
    (x : R) : total vs (fun i => if a = i then x else 0) = x := by
  induction vs with
  | nil => simp at mem
  | cons i vs ih =>
    obtain ⟨fresh, nd'⟩ := List.nodup_cons.mp nd
    rw [total]
    by_cases ha : a = i
    · subst a
      rw [ite_eq_left rfl]
      have z : total vs (fun j => if i = j then x else (0:R)) = 0 := by
        clear mem nd nd' ih
        induction vs with
        | nil => rfl
        | cons j js ih =>
          simp only [List.mem_cons, _root_.not_or] at fresh
          rw [total, ite_eq_right fresh.1, ih fresh.2]
          grind
      rw [z]; grind
    · rw [ite_eq_right ha, ih nd' ((List.mem_cons.mp mem).resolve_left ha)]
      grind

/-- Regroup two directed endpoints into an undirected energy term. -/
theorem edge_charge (vs : List V) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs)
    (src dst : E → V) (w tv : E → R) (h η : V → R) (e : E)
    (distinct : src e ≠ dst e) :
    total vs (fun i => h i * (rowWeight src dst w i e *
      (η i - η (other src dst i e) - radius src dst tv i e * radius src dst tv i e))) =
    w e * (h (src e) - h (dst e)) * (η (src e) - η (dst e)) -
      w e * (h (src e) + h (dst e)) * (tv e * tv e) := by
  let pay := fun i j => h i * (w e * (η i - η j - tv e * tv e))
  have atEnds :
      (fun i => h i * (rowWeight src dst w i e *
        (η i - η (other src dst i e) - radius src dst tv i e * radius src dst tv i e))) =
      (fun i => (if src e = i then pay (src e) (dst e) else 0) +
                (if dst e = i then pay (dst e) (src e) else 0)) := by
    funext i
    unfold radius rowWeight other pay
    by_cases hs : src e = i
    · subst i
      simp only [ite_true, ite_eq_right (Ne.symm distinct)]
      grind
    · simp only [ite_eq_right hs]
      split <;> grind
  rw [atEnds, total_add, total_indicator vs nd _ (allV _), total_indicator vs nd _ (allV _)]
  unfold pay
  grind

omit [DecidableEq V] in
theorem beta_mass (vs : List V) (es : List E) (src dst : E → V)
    (w lam : E → R) (h alpha beta : V → R)
    (inc : Ground.Incidence vs es src dst w lam h alpha beta) :
    total vs beta = total vs h := by
  have b := inc.balance (fun _ => 1)
  rw [total_zero es _ (by intro e; grind)] at b
  simpa only [Semiring.mul_one, AddCommMonoid.add_zero] using b

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

omit [DecidableEq V] in
theorem load_identity {c w h ell lam tv load : R}
    (hc : 0 < c) (rate : c*c*h = ell*lam*w) (flow : c*load = w*tv) :
    ell * (lam * (load*load)) = w*h*(tv*tv) := by
  have hm : c*c * (ell * (lam * (load*load))) = c*c * (w*h*(tv*tv)) := by
    calc
      _ = ell * lam * ((c*load) * (c*load)) := by grind
      _ = (ell*lam*w)*w*(tv*tv) := by rw [flow]; grind
      _ = _ := by rw [← rate]; grind
  have x := Field.mul_inv_cancel (Preorder.ne_of_gt hc)
  grind

variable [DecidableLE R]

omit [DecidableEq V] in
theorem reverse_mag (a b : R) : mag (a-b) = mag (b-a) := by
  unfold mag
  split <;> split <;> grind

theorem radius_is_tv (vs : List V) (src dst : E → V) (tv : E → R)
    (P : V → V → R)
    (htv : ∀ e, 2 * tv e = total vs (fun v => mag (P (dst e) v - P (src e) v))) (i : V) :
    ∀ e, 2 * radius src dst tv i e =
      total vs (fun v => mag (P (other src dst i e) v - P i v)) := by
  intro e
  unfold radius rowWeight other
  by_cases hs : src e = i
  · subst i
    simp only [ite_true]
    exact htv e
  · simp only [ite_eq_right hs]
    by_cases hd : dst e = i
    · subst i
      simp only [ite_true]
      rw [htv e]
      exact congrArg (total vs) (funext fun v => reverse_mag _ _)
    · simp only [ite_eq_right hd]
      rw [total_zero vs _ (by intro v; unfold mag; split <;> grind)]
      grind

omit [DecidableLE R] [DecidableEq V] in
theorem distribute (es : List E) (w tv otherEntropy : E → R) (h η : R)
    (hh : 0 ≤ h)
    (row : total es (fun e => w e * (tv e * tv e)) ≤
      (1 + total es w) * η - total es (fun e => w e * otherEntropy e)) :
    0 ≤ h * η + total es (fun e => h * (w e * (η - otherEntropy e - tv e * tv e))) := by
  have eq : (fun e => w e * (η - otherEntropy e - tv e * tv e)) =
      (fun e => η * w e - w e * otherEntropy e - w e * (tv e * tv e)) := by
    funext e
    grind
  rw [total_scale, eq, total_sub, total_sub, total_scale]
  have pos := OrderedRing.mul_le_mul_of_nonneg_left row hh
  grind

/- Sum the local inequalities with multipliers h, using the balance identity
    in the reverse direction to replace the weighted Laplacian by β. -/
omit [DecidableLE R] in
theorem gather (vs : List V) (es : List E) (src dst : E → V)
    (w lam tv : E → R) (h alpha beta η : V → R)
    (nd : vs.Nodup) (allV : ∀ i, i ∈ vs) (distinct : ∀ e, src e ≠ dst e)
    (inc : Ground.Incidence vs es src dst w lam h alpha beta)
    (hh : ∀ i, 0 < h i)
    (hrow : ∀ i, total es (fun e => rowWeight src dst w i e *
          (radius src dst tv i e * radius src dst tv i e)) ≤
        (1 + total es (rowWeight src dst w i)) * η i -
          total es (fun e => rowWeight src dst w i e * η (other src dst i e))) :
    total es (fun e => w e * (h (src e) + h (dst e)) * (tv e * tv e)) ≤
      total vs (fun i => beta i * η i) := by
  let F := fun i e => h i * (rowWeight src dst w i e *
      (η i - η (other src dst i e) - radius src dst tv i e * radius src dst tv i e))
  have each (i : V) : 0 ≤ h i * η i + total es (F i) :=
    distribute es (rowWeight src dst w i) (radius src dst tv i)
      (fun e => η (other src dst i e)) (h i) (η i) (Preorder.le_of_lt (hh i)) (hrow i)
  have summed := total_nonneg vs _ each
  have eq := funext (fun e => edge_charge vs nd allV src dst w tv h η e (distinct e))
  rw [total_add, total_swap vs es F] at summed
  unfold F at summed
  rw [eq, total_sub] at summed
  rw [inc.balance]
  grind

omit [DecidableLE R] [DecidableEq V] in
theorem entropy_cap (vs : List V) (beta η : V → R) (ell logn : R)
    (hb : ∀ i, 0 ≤ beta i) (mass : total vs beta ≤ 2)
    (hη : ∀ i, η i ≤ logn) (hcost : 2 * logn ≤ ell) (hell : 0 < ell) :
    total vs (fun i => beta i * η i) ≤ ell := by
  have steps (i : V) : 2 * (beta i * η i) ≤ ell * beta i := by
    have g : 2 * η i ≤ ell := by have := hη i; grind
    have h := OrderedRing.mul_le_mul_of_nonneg_right g (hb i)
    grind
  have b := total_mono vs steps
  rw [total_scale, total_scale] at b
  have m := OrderedRing.mul_le_mul_of_nonneg_left mass (Preorder.le_of_lt hell)
  grind

/-- Final per-response price bound. The assumptions include the first-event
    identity for P, defined over all incident edges. In the intended walk,
    stop i v is 1 when i = v and zero elsewhere. -/
theorem price (vs : List V) (es : List E) (src dst : E → V)
    (c w lam load tv : E → R) (h alpha beta : V → R) (ell n : R)
    (L : R → R) (P stop : V → V → R)
    (laws : Weights.LogLaws L) (roots : HasRoots R)
    (nd : vs.Nodup) (allV : ∀ i, i ∈ vs) (distinct : ∀ e, src e ≠ dst e)
    (inc : Ground.Incidence vs es src dst w lam h alpha beta)
    (hc : ∀ e, 0 < c e) (hw : ∀ e, 0 < w e)
    (hh : ∀ i, 0 < h i) (hb : ∀ i, 0 ≤ beta i) (mass : total vs h ≤ 2)
    (hell : 0 < ell) (hcost : 2 * L n ≤ ell)
    (count : total vs (fun _ => (1:R)) = n) (hn : 0 < n)
    (hrate : ∀ e, c e * c e * (h (src e) + h (dst e)) = ell * lam e * w e)
    (hload : ∀ e, c e * load e = w e * tv e)
    (htv : ∀ e, 2 * tv e = total vs (fun v => mag (P (dst e) v - P (src e) v)))
    (hP : ∀ i v, 0 < P i v) (sp : ∀ i, total vs (P i) = 1)
    (hstop : ∀ i v, 0 ≤ stop i v)
    (mix : ∀ i v, (1 + total es (rowWeight src dst w i)) * P i v = stop i v +
      total es (fun e => rowWeight src dst w i e * P (other src dst i e) v)) :
    total es (fun e => lam e * (load e * load e)) ≤ 1 := by
  let η := fun i => entropy vs L (P i)
  have nonneg (i v : V) : 0 ≤ P i v := Preorder.le_of_lt (hP i v)
  have wt (i : V) (e : E) : 0 ≤ rowWeight src dst w i e := by
    unfold rowWeight
    have := hw e
    split
    · exact Preorder.le_of_lt (hw e)
    · split
      · exact Preorder.le_of_lt (hw e)
      · exact le_refl _
  have local_bound (i : V) :=
    row vs es L (rowWeight src dst w i) (P i) (stop i) (fun e => P (other src dst i e))
      (radius src dst tv i) laws roots allV (wt i) (hP i) (sp i) (hstop i)
      (fun e => nonneg (other src dst i e)) (fun e => sp (other src dst i e))
      (radius_is_tv vs src dst tv P htv i) (mix i)
  have g := gather vs es src dst w lam tv h alpha beta η nd allV distinct inc hh local_bound
  have mb := beta_mass vs es src dst w lam h alpha beta inc
  have cap := entropy_cap vs beta η ell (L n) hb (by rw [mb]; exact mass)
    (fun i => entropy_le laws vs (P i) (nonneg i) (sp i) n hn count) hcost hell
  have id := funext (fun e => load_identity (hc e) (hrate e) (hload e))
  rw [← id, total_scale] at g
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hell).mp
  rw [Semiring.mul_one]
  exact le_trans g cap

end UniformCut.Energy
