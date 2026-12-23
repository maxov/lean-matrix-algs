/-
  The stopped-walk certificate from one and the same row equation.
  The electrical current is indexed by the oriented graph edges.
  import Energy gives the row coefficients used to prove the entropy bound.
-/
import Applications.Cut.Uniform.Network.Theory.Energy
import Applications.Cut.Uniform.Network.Theory.Current

namespace UniformCut.Voltages

open Std Lean.Grind CutCertificate CutEntropy Energy Current

variable {R V E : Type} [Field R]

def applyP (vs : List V) (P : V → V → R) (x : V → R) (i : V) : R :=
  total vs (fun v => P i v * x v)

def gradient (src dst : E → V) (w : E → R) (f : V → R) (e : E) : R :=
  w e * (f (src e) - f (dst e))

theorem shift (vs : List V) (P : V → V → R) (x : V → R) (a : R)
    (sp : ∀ i, total vs (P i) = 1) (i : V) :
    applyP vs P (fun v => x v - a) i = applyP vs P x i - a := by
  have eq : (fun v => P i v * (x v - a)) =
      (fun v => P i v * x v - a * P i v) := by funext v; grind
  unfold applyP
  rw [eq, total_sub, total_scale, sp, Semiring.mul_one]

theorem constant (vs : List V) (P : V → V → R) (a : R)
    (sp : ∀ i, total vs (P i) = 1) (i : V) :
    applyP vs P (fun _ => a) i = a := by
  unfold applyP
  have eq : (fun v => P i v * a) = (fun v => a * P i v) := by funext v; grind
  rw [eq, total_scale, sp, Semiring.mul_one]

variable [DecidableEq V]

def stop (i v : V) : R := if i = v then 1 else 0

def current (vs : List V) (src dst : E → V) (w : E → R)
    (P : V → V → R) (U : Cut V R) : E → R :=
  gradient src dst w (applyP vs P (indicator U.side))

/-- The same first-event condition as Energy.price with the unit stopping clock. -/
def Resolvent (es : List E) (src dst : E → V) (w : E → R) (P : V → V → R) : Prop :=
  ∀ i v, (1 + total es (rowWeight src dst w i)) * P i v =
    stop i v + total es (fun e => rowWeight src dst w i e * P (other src dst i e) v)

theorem stop_mass (vs : List V) (nd : vs.Nodup) (allV : ∀ v, v ∈ vs) (i : V) :
    total vs (stop i) = (1:R) := by
  unfold stop
  rw [total_point vs i nd]
  unfold indicator
  rw [ite_eq_left (allV i)]

theorem stop_value (vs : List V) (nd : vs.Nodup) (allV : ∀ v, v ∈ vs) (x : V → R) (i : V) :
    total vs (fun v => stop i v * x v) = x i := by
  have eq : (fun v => stop i v * x v) = (fun v => x i * stop i v) := by
    funext v
    unfold stop
    split <;> grind
  rw [eq, total_scale, stop_mass vs nd allV, Semiring.mul_one]

/-- Apply the matrix equation DP=I to an arbitrary input x by finite summation. -/
theorem apply_equation (vs : List V) (es : List E) (src dst : E → V)
    (w : E → R) (P : V → V → R) (x : V → R)
    (nd : vs.Nodup) (allV : ∀ i, i ∈ vs) (mix : Resolvent es src dst w P) (i : V) :
    (1 + total es (rowWeight src dst w i)) * applyP vs P x i =
      x i + total es (fun e => rowWeight src dst w i e * applyP vs P x (other src dst i e)) := by
  let F := fun e v => rowWeight src dst w i e * (P (other src dst i e) v * x v)
  have one (v : V) : (1 + total es (rowWeight src dst w i)) * (P i v * x v) =
      stop i v * x v + total es (fun e => F e v) := by
    have g : (fun e => F e v) =
        (fun e => x v * (rowWeight src dst w i e * P (other src dst i e) v)) := by
      funext e
      unfold F
      grind
    rw [← Semiring.mul_assoc, mix i v, g, total_scale]
    grind
  have res := congrArg (total vs) (funext one)
  rw [total_scale, total_add, stop_value vs nd allV, ← total_swap es vs F] at res
  unfold F at res
  simp only [total_scale] at res
  exact res

/-- The oriented incidence expression equals the row Laplacian action. -/
theorem divergence_gradient (es : List E) (src dst : E → V)
    (w : E → R) (f : V → R) (i : V) :
    divergence es src dst (gradient src dst w f) i =
      f i * total es (rowWeight src dst w i) -
        total es (fun e => rowWeight src dst w i e * f (other src dst i e)) := by
  rw [← total_scale, ← total_sub]
  unfold divergence
  apply congrArg (total es)
  funext e
  unfold gradient rowWeight other
  by_cases hs : src e = i
  · by_cases hd : dst e = i
    · rw [ite_eq_left hs, ite_eq_left hd, ite_eq_left hs, ite_eq_left hs, hs, hd]
      grind
    · rw [ite_eq_left hs, ite_eq_right hd, ite_eq_left hs, ite_eq_left hs, hs]
      grind
  · by_cases hd : dst e = i
    · rw [ite_eq_right hs, ite_eq_left hd, ite_eq_right hs, ite_eq_right hs, ite_eq_left hd, ite_eq_left hd, hd]
      grind
    · rw [ite_eq_right hs, ite_eq_right hd, ite_eq_right hs, ite_eq_right hs, ite_eq_right hd, ite_eq_right hd]
      grind

theorem resolvent_gradient (vs : List V) (es : List E) (src dst : E → V)
    (w : E → R) (P : V → V → R) (x : V → R)
    (nd : vs.Nodup) (allV : ∀ i, i ∈ vs) (mix : Resolvent es src dst w P) (v : V) :
    divergence es src dst (gradient src dst w (applyP vs P x)) v =
      x v - applyP vs P x v := by
  rw [divergence_gradient]
  have e := apply_equation vs es src dst w P x nd allV mix v
  grind

theorem identity (vs : List V) (es : List E) (src dst : E → V)
    (w : E → R) (P : V → V → R) (U : Cut V R)
    (nd : vs.Nodup) (allV : ∀ i, i ∈ vs) (mix : Resolvent es src dst w P) (v : V) :
    divergence es src dst (current vs src dst w P U) v =
      indicator U.side v - applyP vs P (indicator U.side) v :=
  resolvent_gradient vs es src dst w P (indicator U.side) nd allV mix v

/-- A zero-mean input stays centered. No symmetry assumption is needed. -/
theorem preserve_sum (vs : List V) (es : List E) (src dst : E → V)
    (w : E → R) (P : V → V → R) (x : V → R)
    (nd : vs.Nodup) (allV : ∀ i, i ∈ vs) (mix : Resolvent es src dst w P) :
    total vs (applyP vs P x) = total vs x := by
  have z := divergence_zero vs es src dst allV nd (gradient src dst w (applyP vs P x))
  rw [funext (resolvent_gradient vs es src dst w P x nd allV mix), total_sub] at z
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem stop_nonneg (i v : V) : 0 ≤ (stop i v : R) := by unfold stop; split <;> grind

theorem between (vs : List V) (P : V → V → R) (U : Cut V R)
    (hP : ∀ i v, 0 ≤ P i v) (sp : ∀ i, total vs (P i) = 1) (i : V) :
    0 ≤ applyP vs P (indicator U.side) i ∧ applyP vs P (indicator U.side) i ≤ 1 := by
  have each (v : V) : 0 ≤ P i v * indicator U.side v ∧ P i v * indicator U.side v ≤ P i v := by
    have := hP i v
    unfold indicator
    split <;> grind
  refine ⟨total_nonneg vs _ (fun v => (each v).1), ?_⟩
  have bound := total_mono vs (fun v => (each v).2)
  rw [sp] at bound
  exact bound

variable [DecidableLE R]

theorem bounded_divergence (vs : List V) (es : List E) (src dst : E → V)
    (w : E → R) (P : V → V → R) (U : Cut V R)
    (nd : vs.Nodup) (allV : ∀ i, i ∈ vs) (mix : Resolvent es src dst w P)
    (hP : ∀ i v, 0 ≤ P i v) (sp : ∀ i, total vs (P i) = 1) (v : V) :
    mag (divergence es src dst (current vs src dst w P U) v) ≤ 1 := by
  rw [identity vs es src dst w P U nd allV mix v]
  have s := between vs P U hP sp v
  have x : (indicator U.side v : R) = 0 ∨ (indicator U.side v : R) = 1 := by
    unfold indicator
    split <;> grind
  unfold mag
  split <;> grind

/-- The centered color 2x−1 is a sign on every vertex. Summing its
    product with a difference of two probability rows removes the constant
    and gives exactly twice the difference of the corresponding cut values. -/
theorem voltage_tv (vs : List V) (P : V → V → R) (xs : List V)
    (sp : ∀ i, total vs (P i) = 1) (i j : V) (d : R)
    (tv : 2*d = total vs (fun v => mag (P j v - P i v))) :
    mag (applyP vs P (indicator xs) i - applyP vs P (indicator xs) j) ≤ d := by
  let F := fun v => 2 * (P i v * indicator xs v - P j v * indicator xs v) - (P i v - P j v)
  have point : (fun v => mag (F v)) = fun v => mag (P j v - P i v) := by
    funext v
    unfold F indicator
    split
    · rw [show 2 * (P i v * 1 - P j v * 1) - (P i v - P j v) = P i v - P j v by grind]
      exact reverse_mag _ _
    · rw [show 2 * (P i v * 0 - P j v * 0) - (P i v - P j v) = P j v - P i v by grind]
  have tri := mag_total vs F
  rw [point, ← tv] at tri
  unfold F at tri
  rw [total_sub, total_scale, total_sub, total_sub, sp, sp, show ∀ x : R, x - (1-1) = x by intro x; grind, mag_mul] at tri
  have two : mag (2:R) = 2 := by unfold mag; split <;> grind
  rw [two] at tri
  unfold applyP
  grind

theorem edge (vs : List V) (src dst : E → V)
    (c w load tv : E → R) (P : V → V → R) (U : Cut V R)
    (hw : ∀ e, 0 < w e) (sp : ∀ i, total vs (P i) = 1)
    (hload : ∀ e, c e * load e = w e * tv e)
    (htv : ∀ e, 2 * tv e = total vs (fun v => mag (P (dst e) v - P (src e) v))) (e : E) :
    mag (current vs src dst w P U e) ≤ c e * load e := by
  have eq : mag (w e) = w e := by have := hw e; unfold mag; split <;> grind
  unfold current gradient
  rw [mag_mul, eq, hload]
  exact OrderedRing.mul_le_mul_of_nonneg_left
    (voltage_tv vs P U.side sp (src e) (dst e) (tv e) (htv e))
    (Preorder.le_of_lt (hw e))

/-- Earlier normalizations can only be smaller than the last one.
    Nonnegativity of each load follows from the edge inequality itself. -/
theorem final_edge (vs : List V) (src dst : E → V)
    (c cfinal w load tv : E → R) (P : V → V → R) (U : Cut V R)
    (hc : ∀ e, 0 < c e) (inc : ∀ e, c e ≤ cfinal e)
    (hw : ∀ e, 0 < w e) (sp : ∀ i, total vs (P i) = 1)
    (hload : ∀ e, c e * load e = w e * tv e)
    (htv : ∀ e, 2 * tv e = total vs (fun v => mag (P (dst e) v - P (src e) v))) (e : E) :
    mag (current vs src dst w P U e) ≤ cfinal e * load e := by
  have est := edge vs src dst c w load tv P U hw sp hload htv e
  have lp : 0 ≤ load e := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (hc e)).mp
    rw [Semiring.mul_zero]
    exact le_trans (mag_nonneg _) est
  exact le_trans est (OrderedRing.mul_le_mul_of_nonneg_right (inc e) lp)

end UniformCut.Voltages
