import Algorithms.Solvers.SDP.Theory.Relative
import Algorithms.Solvers.SDP.Theory.Stack
import Algorithms.Solvers.SDP.Theory.CheckSlack

/-!
# Bounded minimization with exact equations and residual certificates

Use the nonpivot coordinates as variables and insert every original box
inequality before elimination. The permitted additive violation applies
to both the matrix inequalities and the original coordinate bounds.
The equations are exact. Every comparison is against the original
unrelaxed problem. A zero-radius box is decided directly at the origin.
-/
namespace MatrixAlgorithms.SDP.Equations
open Matrix Ellipsoid MatrixAlgorithms.Rational.Equations

variable {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (L : System d) (c : Fin d → ℚ) (R ε δ : ℚ)

abbrev order (R : ℚ) := (system A b (boxed L R)).orderSum

def model (R : ℚ) : Pencil (k A) (order A b L R) :=
  (system A b (boxed L R)).stack

abbrev Result (R : ℚ) := Option (Answer d (order A b L R))

/-- A failure here is witnessed by an inconsistent equation system or
the rejection of the unique candidate in a singleton box. -/
def available (R : ℚ) : Bool :=
  if R = 0 then decide (b = 0) && (System.oracle L 0).isNone else consistent A b

def bounded : Result A b L R :=
  if available A b L R then
    if R = 0 then some ⟨0,0,0⟩
    else
      let a := (model A b L R).bounded (c ᵥ* N A) R ε δ
      some ⟨lift A b a.x,a.t,a.Y⟩
  else none

/-- A rational verifier for arbitrary proposed outputs, independent of
how the point or dual matrix was computed. -/
def check (result : Result A b L R) : Bool :=
  result.elim (!(available A b L R)) fun a =>
    if a.t ≤ δ then
      decide (A *ᵥ a.x = b) && (decide (R ≠ 0) || decide (a.t = 0)) &&
        (model A b L R).checkSlack (c ᵥ* N A) R ε δ (project A a.x) a.t a.Y
    else (model A b L R).reject (c ᵥ* N A) R a.Y

def Infeasible (R : ℚ) := ∀ x, InBox R x → ¬ Feasible A b L x

/-- The two failure cases both certify actual bounded infeasibility.
A successful primal output includes an explicit common residual t. -/
def Valid (result : Result A b L R) :=
  match result with
  | none => Infeasible A b L R
  | some a =>
    if a.t ≤ δ then
      A *ᵥ a.x = b ∧ 0 ≤ a.t ∧ a.t ≤ δ ∧ (R = 0 → a.t = 0) ∧
      InBox ((R:ℝ) + a.t) (embed a.x) ∧ System.Margin L (-(a.t:ℝ)) (embed a.x) ∧
      ∀ x, InBox R x → Feasible A b L x → embed c ⬝ᵥ embed a.x ≤ embed c ⬝ᵥ x + ε
    else Infeasible A b L R

variable {A b L c R ε δ}

theorem projection {x : Fin d → ℝ} (hx : InBox R x) (h : Feasible A b L x) :
    InBox R (project A x) ∧ (model A b L R).Feasible (project A x) := by
  refine ⟨project_bounded A hx,?_⟩
  rw [model,System.stack_feasible,system_feasible,liftReal_project A b h.1,boxed_feasible]
  exact ⟨h.2,hx⟩

private theorem feasible_available {x : Fin d → ℝ} (hx : InBox R x) (h : Feasible A b L x) :
    available A b L R = true := by
  rw [available]
  split
  next hr =>
    subst R
    have hzero : x = 0 := by ext i; simpa using hx i
    subst x
    have hb : b = 0 := by
      ext i
      simpa [embed] using (congrFun h.1 i).symm
    have hz : embed (0 : Fin d → ℚ) = 0 := by ext; simp [embed]
    simp [hb,System.accepted,hz,h.2]
  next => exact (consistent_iff_real A b).mpr ⟨x,h.1⟩

theorem check_sound {a : Result A b L R} (h : check A b L c R ε δ a) :
    Valid A b L c R ε δ a := by
  cases a with
  | none =>
    exact fun _ hx hf => by simp [check,feasible_available hx hf] at h
  | some a =>
    simp only [check,Option.elim_some,Valid] at h ⊢
    split at h
    next ht =>
      rw [ite_eq_left ht]
      simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
      obtain ⟨⟨ha,hzero⟩,ok⟩ := h
      obtain ⟨hp,hd,hm,hobj⟩ := Pencil.checkSlack_sound ok
      have lifted : liftReal A b (embed (project A a.x)) = embed a.x := by
        unfold embed
        rw [liftReal_cast,lift_project A b ha]
      rw [model,System.stack_margin,system_margin,lifted,boxed_margin,sub_neg_eq_add] at hm
      refine ⟨ha,hp,hd,fun hr => hzero.resolve_left (not_not.mpr hr),hm.2,hm.1,?_⟩
      intro x hx hf
      obtain ⟨hy,fy⟩ := projection hx hf
      have eq := objective A b c (embed (project A a.x))
      rw [lifted] at eq
      have ex := objective A b c (project A x)
      rw [liftReal_project A b hf.1] at ex
      rw [eq,ex,add_assoc]
      exact add_le_add_right (hobj _ hy fy) _
    next ht =>
      rw [ite_eq_right ht]
      intro x hx hf
      obtain ⟨hy,fy⟩ := projection hx hf
      exact Pencil.reject_sound h _ hy fy


theorem bounded_checked (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (L : System d)
    (c : Fin d → ℚ) (hr : 0 ≤ R) (he : 0 < ε) (hd : 0 < δ) :
    check A b L c R ε δ (bounded A b L c R ε δ) = true := by
  rw [bounded]
  split
  next hok =>
    split
    next hz =>
      subst R
      simp [available,System.accepted] at hok
      obtain ⟨hb,hf⟩ := hok
      have hzero : embed (0 : Fin d → ℚ) = 0 := by ext; simp [embed]
      have hx : Feasible A b L (embed 0) := by
        refine ⟨?_,hf⟩
        rw [hzero,hb,mulVec_zero]
        ext; simp [embed]
      have hm := (projection (R := 0) (x := embed 0) (by
        intro i; simp [hzero]) hx).2
      have hproj : project A (embed 0) = embed 0 := by ext; simp [project,embed]
      rw [hproj] at hm
      have ok := Pencil.zero_slack_checked (c := c ᵥ* N A) hm he.le hd.le
      have p : project A (0 : Fin d → ℚ) = 0 := rfl
      simpa [check,hd.le,mulVec_zero,p,hb] using ok
    next hz =>
      have hc : consistent A b = true := by simpa [available,hz] using hok
      have ok := (model A b L R).bounded_slack_checked (c ᵥ* N A) (hr.lt_of_ne (Ne.symm hz)) he hd
      dsimp only at ok
      split at ok <;> rename_i ht <;> simpa [check,lift_spec A b hc,project_lift,hz,ht] using ok
  next hok => simp [check,hok]

theorem bounded_spec (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (L : System d)
    (c : Fin d → ℚ) (hr : 0 ≤ R) (he : 0 < ε) (hd : 0 < δ) :
    Valid A b L c R ε δ (bounded A b L c R ε δ) :=
  check_sound (bounded_checked A b L c hr he hd)

end MatrixAlgorithms.SDP.Equations
