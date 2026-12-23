/-
  The deterministic slow branch. We return a nonempty sweep cut with at most
  half the vertices. Its boundary cost is measured with the original
  normalized capacities c, although the energy uses the constructed rates w.
-/
import Applications.Cut.Uniform.Network.Theory.Ground
import Algorithms.Cut.Common.Theory.Sweep

namespace UniformCut.Slow
open Std Lean.Grind CutCertificate

variable {R V E : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

/-- The two signs of a median shift of f are sufficient. -/
theorem cheap_at (vs : List V) (es : List E) (src dst : E → V)
    (c w lam : E → R) (h f alpha beta : V → R) (A ell m : R)
    (allV : ∀ v, v ∈ vs) (hc : ∀ e, 0 ≤ c e)
    (inc : Ground.Incidence vs es src dst w lam h alpha beta)
    (hw : ∀ e, 0 < w e) (hh : ∀ i, 0 < h i)
    (hrate : ∀ e, c e * c e * (h (src e) + h (dst e)) = ell * lam e * w e)
    (hdom : ∀ i, alpha i ≤ 2 * beta i)
    (hA : 0 < A) (hell : 0 ≤ ell) (hcost : 8*ell ≤ A*A)
    (center : total vs f = 0) (nonzero : 0 < total vs (fun i => f i * f i))
    (med : Sweep.Median vs (fun i => f i - m))
    (energy : total es (fun e => w e * ((f (src e) - f (dst e)) * (f (src e) - f (dst e)))) ≤
      total vs (fun i => f i * f i)) :
    ∃ b : Bool, ∃ r : R, 0 ≤ r ∧
      Sweep.Good vs es src dst c A (Sweep.side b (fun i => f i - m) r) := by
  have e := Ground.shifted_energy vs es src dst w f m center energy
  have n := Ground.centered_norm vs f m center
  have g := Ground.bound vs es src dst c w lam h (fun i => f i - m) alpha beta A ell
    inc hw hh hrate hdom hA hell hcost e
  exact Sweep.cheap vs es src dst c _ A allV hc med (by grind) g

/-- Take any nonzero, centered low-energy vector. The sweep induction includes
    median selection and accounts for repeated vertex values. -/
theorem cheap (vs : List V) (es : List E) (src dst : E → V)
    (c w lam : E → R) (h f alpha beta : V → R) (A ell : R)
    (allV : ∀ v, v ∈ vs) (hc : ∀ e, 0 ≤ c e)
    (inc : Ground.Incidence vs es src dst w lam h alpha beta)
    (hw : ∀ e, 0 < w e) (hh : ∀ i, 0 < h i)
    (hrate : ∀ e, c e * c e * (h (src e) + h (dst e)) = ell * lam e * w e)
    (hdom : ∀ i, alpha i ≤ 2 * beta i)
    (hA : 0 < A) (hell : 0 ≤ ell) (hcost : 8*ell ≤ A*A)
    (center : total vs f = 0) (nonzero : 0 < total vs (fun i => f i * f i))
    (energy : total es (fun e => w e * ((f (src e) - f (dst e)) * (f (src e) - f (dst e)))) ≤
      total vs (fun i => f i * f i)) :
    ∃ m : R, ∃ b : Bool, ∃ r : R, 0 ≤ r ∧
      Sweep.Good vs es src dst c A (Sweep.side b (fun i => f i - m) r) := by
  obtain ⟨m, med⟩ := Sweep.median vs f
  exact ⟨m, cheap_at vs es src dst c w lam h f alpha beta A ell m allV hc inc
    hw hh hrate hdom hA hell hcost center nonzero med energy⟩

/-- The spectral side of the dichotomy in quadratic form. -/
def Gap (vs : List V) (P : (V → R) → V → R) : Prop :=
  ∀ x : V → R, total vs x = 0 →
    total vs (fun v => x v * x v) ≤ 4 * total vs (fun v => x v * (x v - P x v))

/-- A returned cut is explicitly the indicator of one of the two threshold
    sets of a shifted potential. The membership test is strict. -/
def Found (vs : List V) (es : List E) (src dst : E → V) (c : E → R) (A : R) : Prop :=
  ∃ f : V → R, ∃ m : R, ∃ b : Bool, ∃ r : R, 0 ≤ r ∧
    Sweep.Good vs es src dst c A (Sweep.side b (fun i => f i - m) r)

omit [DecidableLE R] in
theorem square_bound (vs : List V) (x f : V → R) :
    4 * total vs (fun i => x i * f i) ≤
      total vs (fun i => x i * x i) + 4 * total vs (fun i => f i * f i) := by
  have p (i : V) : 4 * (x i * f i) ≤ x i * x i + 4 * (f i * f i) := by
    have sq := OrderedRing.sq_nonneg (a := x i - 2 * f i)
    grind
  have h := total_mono vs p
  rw [total_scale, total_add, total_scale] at h
  exact h

variable [DecidableEq V]

/-- A resolvent solve is sufficient. There are no eigenvector or invertibility
    hypotheses in the dichotomy. -/
def Solves (vs : List V) (es : List E) (src dst : E → V)
    (w : E → R) (P : (V → R) → V → R) : Prop :=
  ∀ x i, x i = P x i + total vs
    (fun j => Ground.adj es src dst w i j * (P x i - P x j))

omit [DecidableLE R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem test (vs : List V) (es : List E) (src dst : E → V)
    (w : E → R) (P : (V → R) → V → R)
    (nd : vs.Nodup) (allV : ∀ v, v ∈ vs)
    (solve : Solves vs es src dst w P) (x g : V → R) :
    total vs (fun i => x i * g i) =
      total vs (fun i => P x i * g i) +
      total es (fun e => w e * (P x (src e) - P x (dst e)) * (g (src e) - g (dst e))) := by
  have row (i : V) : x i * g i = P x i * g i +
      total vs (fun j => Ground.adj es src dst w i j * (P x i - P x j)) * g i := by
    rw [solve x i]
    grind
  simp only [row, total_add, Ground.green vs es src dst w (P x) g nd allV]

omit [DecidableLE R] in
theorem witness (vs : List V) (es : List E) (src dst : E → V)
    (w : E → R) (P : (V → R) → V → R)
    (nd : vs.Nodup) (allV : ∀ v, v ∈ vs)
    (solve : Solves vs es src dst w P) (x : V → R)
    (center : total vs x = 0)
    (bad : ¬ total vs (fun v => x v * x v) ≤ 4 * total vs (fun v => x v * (x v - P x v))) :
    total vs (P x) = 0 ∧ 0 < total vs (fun i => P x i * P x i) ∧
    total es (fun e => w e * ((P x (src e) - P x (dst e)) * (P x (src e) - P x (dst e)))) ≤
      total vs (fun i => P x i * P x i) := by
  have hc := test vs es src dst w P nd allV solve x (fun _ => 1)
  rw [total_zero es _ (by intro; grind)] at hc
  simp only [Semiring.mul_one, Semiring.add_zero, center] at hc
  have he := test vs es src dst w P nd allV solve x (P x)
  simp only [Semiring.mul_assoc] at he
  have form (v : V) : x v * (x v - P x v) = x v * x v + (-1) * (x v * P x v) := by grind
  simp only [form, total_add, total_scale] at bad
  have hs := square_bound vs x (P x)
  have nn : 0 ≤ total vs (fun i => x i * x i) := by
    apply CutCertificate.total_nonneg
    intro i
    have := OrderedRing.sq_nonneg (a := x i)
    grind
  exact ⟨hc.symm, by grind, by grind⟩

/-- Either the resolvent has a gap on every centered input, or a threshold
    cut is cheap. This is a deterministic implication. It does not claim to
    find an input violating the gap in near-linear time. -/
theorem dichotomy (vs : List V) (es : List E) (src dst : E → V)
    (c w lam : E → R) (h alpha beta : V → R) (A ell : R)
    (P : (V → R) → V → R) (nd : vs.Nodup) (allV : ∀ v, v ∈ vs)
    (hc : ∀ e, 0 ≤ c e) (inc : Ground.Incidence vs es src dst w lam h alpha beta)
    (hw : ∀ e, 0 < w e) (hh : ∀ i, 0 < h i)
    (hrate : ∀ e, c e * c e * (h (src e) + h (dst e)) = ell * lam e * w e)
    (hdom : ∀ i, alpha i ≤ 2 * beta i)
    (hA : 0 < A) (hell : 0 ≤ ell) (hcost : 8*ell ≤ A*A)
    (solve : Solves vs es src dst w P) :
    Found vs es src dst c A ∨ Gap vs P := by
  by_cases found : Found vs es src dst c A
  · exact Or.inl found
  right
  intro x center
  apply Classical.byContradiction
  intro bad
  obtain ⟨zero, pos, low⟩ := witness vs es src dst w P nd allV solve x center bad
  exact found ⟨P x, cheap vs es src dst c w lam h (P x) alpha beta A ell allV hc inc
    hw hh hrate hdom hA hell hcost zero pos low⟩

end UniformCut.Slow
