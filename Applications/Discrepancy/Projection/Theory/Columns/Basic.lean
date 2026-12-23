import Applications.Discrepancy.Curvature.Theory.Tangent
import Applications.Discrepancy.Rounding.Theory.Trajectory

/-!
# Rational projected directions on the actual trajectory

The branch chosen here must use explicit binomial slopes and a normalized
column of the weighted projection of the actual slack Jacobian. The
existence proof certifies that these finite choices suffice.
-/
namespace MatrixDiscrepancy
open Matrix Binomial StepCount
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
variable {δ γ ι : Type} [Fintype ι] [Fintype δ] [DecidableEq δ]
variable {p b n d r m : ℕ}

theorem column_trial [DecidableEq ι] [Nonempty ι]
    (e : Fin (Fintype.card ι) ≃ ι) (f : Fin (Fintype.card (ι ⊕ ι)) ≃ (ι ⊕ ι))
    {p : ℕ} {B : ι → Matrix δ δ ℂ}
    {A : ∀ i, SpectralCap (B i) p} {K M : Matrix δ δ ℂ} {x r : ι → ℝ}
    (hp : 2 ≤ p) (hf : Feas A K x r M) (X U : ι → Matrix δ δ ℂ)
    (hX : ∀ i, (X i).IsHermitian) (hU : ∀ i, (U i).IsHermitian)
    (hQX : ∀ i, (A i).Q * X i = X i) (hQU : ∀ i, (A i).Q * U i = U i)
    (heq : ∀ i, (p:ℝ) • X i ^ 2 ≤ U i)
    (hbound : ∀ i, U i ≤ (4 / ((p:ℝ) * r i ^ 2)) • (1 : Matrix δ δ ℂ))
    (hQ : ∀ i, (A i).Q ∈ gaussianRat.matrix) (hM : M ∈ gaussianRat.matrix)
    (hx : ∀ i, RQ (x i)) (hr : ∀ i, RQ (r i))
    (hXq : ∀ i, X i ∈ gaussianRat.matrix) (hUq : ∀ i, U i ∈ gaussianRat.matrix)
    {c : ℝ} (hb : 1 ≤ c) (hv : value A x r M ≤ c) :
    let C := fun i => compMat (A i)
    let g := fun i => gap (A i) (x i) (r i) M
    let L := totL p C M g
    ∃ h u : ι → ℝ, FromColumn e f p M⁻¹ L X U r (trialJac X U p C M x r) h u ∧
      (∀ i, RQ (h i) ∧ RQ (u i)) ∧ (∀ i, |h i| ≤ 1 ∧ |u i| ≤ 1) ∧
      deriv (deriv (trialValue A M X U x r h u)) 0 ≤ -1 / (48*c) := by
  intro C g L
  have hpos : ∀ Y : Matrix δ δ ℂ, Y.PosSemidef → 0 ≤ L Y :=
    fun _ hY => totL_nonneg hf.pd hY
  have hslack (i : ι) : 25 * (1 + (((8:ℝ) • ((A i).Q * M⁻¹ * (A i).Q)) ^ p).trace.re)
      < r i ^ 2 / (4 - x i ^ 2) := by
    rw [← cap_moment]
    exact sub_pos.mp (hf.slack i)
  have axes (i : ι) := axis_bounds hp hf.pd.inv.posSemidef (A i).hermQ (A i).idemQ
    (hX i) (hU i) (hQX i) (hQU i) (heq i) (hbound i) (hf.cube i) (hf.pos i) (hslack i)
  obtain ⟨h1,h2,h3⟩ := rational_data hQ hM hx hr hXq hUq
  obtain ⟨h, u, hcert, hq, hvel, hunit, hj, _, hc⟩ := rational_good_direction e f X U M⁻¹ L p r (trialJac X U p C M x r)
    hX hU hf.pd.inv.posSemidef hpos hf.pos (fun i => hpos _ (axes i).1)
    (fun i => linear_smul_ineq hpos (axes i).2.1)
    (fun i => linear_smul_ineq hpos (axes i).2.2)
    hr h1 h2 h3
  refine ⟨h,u,hcert,hq,hvel,curvature_of_unit hp hf hb hv X U h u hX hU heq hunit ?_ hc⟩
  intro i
  exact (sub_eq_zero.mp (congrFun hj i)).symm

namespace Algorithm
variable {goal : γ → Prop}
namespace State
variable (y : State δ goal p b)

/-- The first block of columns moves the signs. The second moves the scales.
Both blocks use the current enumeration of active coordinates. -/
def blocks : Fin (Fintype.card (y.I ⊕ y.I)) ≃ (y.I ⊕ y.I) :=
  ((finCongr Fintype.card_sum).trans finSumFinEquiv.symm).trans (y.enum.sumCongr y.enum)

def Projected (m : ℕ) (v : y.Branch) : Prop :=
  let C := fun i => compMat (y.A i)
  let g := fun i => gap (y.A i) (y.x i) (y.r i) y.M
  let L := totL p C y.M g
  (∀ i, v.X i = gridX (y.B i) (y.A i).Q m p (y.x i) (y.r i)) ∧
  (∀ i, v.U i = gridU (y.B i) (y.A i).Q m p (y.x i) (y.r i)) ∧
  (∀ i, RQ (v.h i) ∧ RQ (v.u i)) ∧
  FromColumn y.enum y.blocks p y.M⁻¹ L v.X v.U y.r (trialJac v.X v.U p C y.M y.x y.r) v.h v.u

theorem projected_exists (q : Budget δ p b) (hv : y.pot ≤ b) (hd : y.done = false)
    (s : y.RationalData m) :
    ∃ v, y.Projected m v := by
  have hc : Fintype.card y.I ≠ 0 := of_decide_eq_false hd
  have : Nonempty y.I := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hc)
  let X := fun i => gridX (y.B i) (y.A i).Q m p (y.x i) (y.r i)
  let U := fun i => gridU (y.B i) (y.A i).Q m p (y.x i) (y.r i)
  have plane (i : y.I) : GridPlane (y.A i) m (y.x i) (y.r i) := by
    rw [s.caps i]
    exact bcap_plane _ _ _ _ _ _ _ _ _ (y.feas.cube i) (y.feas.pos i)
  have hX (i : y.I) : (X i).IsHermitian := (plane i).1
  have hU (i : y.I) : (U i).IsHermitian := (plane i).2.1
  have heq (i : y.I) : (p:ℝ) • X i ^ 2 ≤ U i := (plane i).2.2.2.2.1
  have hb (i : y.I) : U i ≤ (4 / ((p:ℝ) * y.r i ^ 2)) • (1 : Matrix δ δ ℂ) :=
    (plane i).2.2.2.2.2.1
  have hn (i : y.I) := slope_norms q.order (y.feas.eight i) (hX i) (heq i) (hb i)
  have slopes (i : y.I) : X i ∈ gaussianRat.matrix ∧ U i ∈ gaussianRat.matrix := by
    obtain ⟨⟨x,hx⟩,⟨r,hr⟩⟩ := s.coords i
    unfold X U gridX gridU
    rw [← hx, ← hr]
    exact (cap_and_slopes_rational (s.base i) (s.support i) m p x r).2
  obtain ⟨h,u,hcert,hq,hvel,hbend⟩ := column_trial y.enum y.blocks q.order y.feas X U hX hU
    (fun i => (plane i).2.2.1) (fun i => (plane i).2.2.2.1) heq hb
    s.support s.margin_rational (fun i => (s.coords i).1) (fun i => (s.coords i).2)
    (fun i => (slopes i).1) (fun i => (slopes i).2)
    (by linarith [q.lb] : (1 : ℝ) ≤ b) hv
  let v : y.Branch := ⟨X,U,h,u,hX,hU,fun i => (hn i).1,fun i => (hn i).2,hvel,
    fun i => (plane i).2.2.2.2.2.2,hbend⟩
  exact ⟨v,fun _ => rfl,fun _ => rfl,hq,hcert⟩

end State

open Classical in
def columnChoice (q : Budget δ p b) (m : ℕ) : Selector δ goal p b :=
  fun y hv hd => if h : ∃ v, y.Projected m v then h.choose else select q y hv hd

theorem columnChoice_spec (q : Budget δ p b) {y : State δ goal p b}
    (hv : y.pot ≤ b) (hd : y.done = false)
    (s : y.RationalData m) :
    y.Projected m (columnChoice q m y hv hd) := by
  have h := y.projected_exists q hv hd s
  rw [columnChoice, dite_eq_left h]
  exact h.choose_spec

namespace Input
variable (a : Input n d r)
def pickColumn : a.Choose := columnChoice (parameters n d r) (degree n d r)
def round := a.solveWith a.pickColumn

theorem directions
    {y : a.Space} (hy : Visited (a.searcher a.pickColumn) (limit n d) a.initial y)
    (hv : y.pot ≤ (limit n d:ℝ)) (hd : y.done = false) :
    y.Projected (degree n d r) (a.pickColumn y hv hd) :=
  columnChoice_spec (parameters n d r) hv hd
    (a.visited_rational a.pickColumn hy)

/-- Polynomially many accepted updates, halving levels and true potential
comparisons. No termination or analytic assumptions on a generator occur here. -/
theorem round_correct :
    let b := limit n d
    let report := counts (a.searcher a.pickColumn) b (2000 * b^66) a.initial
    ∃ s, a.round = some s ∧ (∀ i, s i = 1 ∨ s i = -1) ∧
      ‖∑ i, (s i - (a.z i:ℝ)) • a.A i‖ ≤
        32 * Real.sqrt ((max 2 (Nat.clog 2 (2*r)) : ℕ) : ℝ) * Real.sqrt ‖∑ i, a.A i ^ 2‖ ∧
      report.checks ≤ 2000 * b^66 + 1 ∧
      report.scales ≤ 2000 * b^66 * (32 * Nat.clog 2 b) ∧
      report.tested ≤ report.listed ∧ report.listed ≤ report.scales * 2 := by
  obtain ⟨j,y,_,h,hj,_,hs,hc,ht,hl⟩ := a.trajectory a.pickColumn
  exact ⟨y.output,h,hs.1,hs.2,hc.trans_le (Nat.add_le_add_right hj 1),
    ht.trans (Nat.mul_le_mul hj ((Nat.sub_le _ _).trans (depth_le _))),hl⟩

end Input
end Algorithm
end
end MatrixDiscrepancy
