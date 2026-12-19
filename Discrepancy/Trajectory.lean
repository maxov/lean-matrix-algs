import Discrepancy.Solve
import Discrepancy.RationalDirection
import Discrepancy.RationalData
import Discrepancy.GridSlopes
import RealRAM.Rules

/-! Rationality on the actual trajectory. A freeze removes a signed
summand from the target. A move adds two rational mesh increments,
even before proving that the chosen direction is rational. -/
namespace MatrixDiscrepancy.Algorithm
open Matrix StepCount Binomial
open scoped Matrix.Norms.L2Operator

variable {δ γ : Type} [Fintype δ] [DecidableEq δ]
variable {goal : γ → Prop} {p b n d r m : ℕ}

namespace State

structure RationalData (y : State δ goal p b) (m : ℕ) : Prop where
  degree : 0 < m
  order : 2 ≤ p
  base : ∀ i, y.B i ∈ gaussianRat.matrix
  caps : ∀ i, y.A i = bcap (y.B i) (y.herm i) (y.small i) m p degree order
  target : y.K ∈ gaussianRat.matrix
  coords : ∀ i, RQ (y.x i) ∧ RQ (y.r i)
  margin : y.M = (16 : ℝ) • 1 ∨ y.M = y.K - ∑ i, (y.A i).H (y.x i) (y.r i)

namespace RationalData
variable {y : State δ goal p b}

theorem support (s : y.RationalData m) (i : y.I) : (y.A i).Q ∈ gaussianRat.matrix := by
  rw [s.caps i]
  exact bcap_Q_rational _ _ _ _ _ _ _ (s.base i)

theorem margin_rational (s : y.RationalData m) : y.M ∈ gaussianRat.matrix := by
  rcases s.margin with h|h
  · rw [h]
    simpa only [Rat.cast_ofNat] using
      rat_smul_mem (δ := δ) (16 : ℚ) gaussianRat.matrix.one_mem
  rw [h]
  refine gaussianRat.matrix.sub_mem s.target (gaussianRat.matrix.sum_mem fun i _ => ?_)
  obtain ⟨⟨x,hx⟩,⟨r,hr⟩⟩ := s.coords i
  rw [s.caps i, ← hx, ← hr]
  exact bcap_rational _ _ _ _ _ _ _ x r (s.base i)

theorem potential (s : y.RationalData m) : RQ y.pot := by
  obtain ⟨q,hq⟩ := Scale.trace_rational (gaussian_inverse s.margin_rational)
  choose r hr using fun i => (s.coords i).2
  choose g hg using fun i => gap_rational (s.support i) s.margin_rational
    (s.coords i).1 (s.coords i).2
  refine ⟨q + ∑ i, (r i + (g i)⁻¹), ?_⟩
  have hq' : (q : ℝ) = moment 1 1 y.M := by simpa [moment] using hq.symm
  simp [State.pot, value, hq', hr, hg]

private theorem add_rnd {x : ℝ} (hx : RQ x) (k : ℕ) (w : ℝ) : RQ (x + rnd k w) := by
  obtain ⟨q,rfl⟩ := hx
  rw [rnd_grid]
  exact ⟨_, Rat.cast_add _ _⟩

theorem drop_reset (s : y.RationalData m) (i : y.I) (w η : ℝ) (hw : w = 1 ∨ w = -1)
    (hf : Feas (B := fun j : {j // j ≠ i} => y.B j.val) (fun j => y.A j.val)
      (y.K - w • (y.B i)) (fun j => y.x j.val) (fun j => y.r j.val)
      (y.M - η • (1 : Matrix δ δ ℂ))) :
    (y.drop i w η hw hf).reset.RationalData m := by
  refine ⟨s.degree, s.order, fun j => s.base j.val, fun j => s.caps j.val,
    gaussianRat.matrix.sub_mem s.target ?_, fun j => s.coords j.val, Or.inr rfl⟩
  change w • y.B i ∈ gaussianRat.matrix
  rcases hw with rfl|rfl
  · rw [one_smul]
    exact s.base i
  · rw [neg_one_smul]
    exact gaussianRat.matrix.neg_mem (s.base i)

theorem freeze_reset (s : y.RationalData m) (q : Budget δ p b)
    (hv : y.pot ≤ b) (k : ℕ) (ht : step k ≤ 1 / (2 * (b:ℝ)^9)) (hn : y.Near k) :
    (y.freeze q hv k ht hn).val.reset.RationalData m := by
  unfold State.freeze
  apply s.drop_reset
  exact (y.snap hn).1

theorem next_reset (s : y.RationalData m) (q : Budget δ p b)
    (hv : y.pot ≤ b) (k : ℕ) (ht : step k ≤ 1 / (2 * (b:ℝ)^9))
    (hn : ¬ y.Near k) (v : y.Branch) (w z : y.I → ℝ)
    (hw : ∀ i, |w i| ≤ 1 ∧ |z i| ≤ 1) :
    (y.next q hv k ht hn v w z hw).val.reset.RationalData m := by
  refine ⟨s.degree, s.order, s.base, s.caps, s.target, ?_, Or.inr rfl⟩
  intro i
  exact ⟨add_rnd (s.coords i).1 k _, add_rnd (s.coords i).2 k _⟩

theorem candidate (s : y.RationalData m) (q : Budget δ p b)
    (pick : Selector δ goal p b) {k : ℕ} {t : Bool × State δ goal p b}
    (ht : t ∈ y.candidates q pick k) : t.2.RationalData m := by
  unfold State.candidates at ht
  split at ht
  · rename_i ok
    split at ht
    · rename_i hn
      obtain rfl := List.mem_singleton.mp ht
      exact s.freeze_reset q ok.2.1 k ok.2.2 hn
    · rename_i hn
      let v := pick y ok.2.1 ok.1
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact s.next_reset q ok.2.1 k ok.2.2 hn v v.h v.u v.vel
      · obtain rfl := List.mem_singleton.mp ht'
        exact s.next_reset q ok.2.1 k ok.2.2 hn v (-v.h) (-v.u)
          (by simpa only [Pi.neg_apply, abs_neg] using v.vel)
  · simp at ht

theorem visited {a : State δ goal p b} (s : a.RationalData m)
    (q : Budget δ p b) (pick : Selector δ goal p b) (hv : a.pot ≤ b)
    (hy : Visited (machine q pick) b a y) : y.pot ≤ b ∧ y.RationalData m := by
  induction hy with
  | start => exact ⟨hv,s⟩
  | @next x w k flag _ hd he ih =>
    obtain ⟨j, ⟨tag,v⟩, heq, _, _, ht, _, _, hgain⟩ :=
      search_progress (certified q pick).valid hd ih.1
    rw [he] at heq
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq) |>.imp_right Prod.mk.inj
    have hn : 0 ≤ 1 / (2000 * (b:ℝ)^65) := by positivity
    exact ⟨(sub_nonneg.mp (hn.trans hgain)).trans ih.1, ih.2.candidate q pick ht⟩

end RationalData
end State

/-- Compare the decrease in potential against the required improvement.
Bank 0 holds the two potentials and threshold. Equality counts as success. -/
def trialTest : RealRAM.Extended 0 :=
  .branch (.below (.sub (.load 0 (.lit 0)) (.load 0 (.lit 1))) (.load 0 (.lit 2)))
    (.store 1 (.lit 0) .zero) (.store 1 (.lit 0) .one)

open RealRAM in
theorem trialTest_spec (v w c : ℚ) :
    Hoare trialTest
      (fun s => s.scalar 0 0 = v ∧ s.scalar 0 1 = w ∧ s.scalar 0 2 = c)
      (fun s => s.scalar 1 0 = if c ≤ v - w then 1 else 0) 12 := by
  rintro s ⟨hv,hw,hc⟩
  simp only [trialTest, Code.run, NatExpr.eval, ScalarExpr.eval, Test.eval, Usage.append, Test.read, ScalarExpr.read, NatExpr.read, hv, hw, hc,
    ← Rat.cast_sub, Rat.cast_lt, decide_eq_true_eq]
  by_cases h : c ≤ v - w
  · simp [h, not_lt.mpr h, Memory.write, Test.cost, ScalarExpr.cost, NatExpr.cost]
  · simp [h, lt_of_not_ge h, Memory.write, Test.cost, ScalarExpr.cost, NatExpr.cost]

namespace Input
variable (a : Input n d r)

theorem initial_rational : a.initial.RationalData (degree n d r) := by
  refine ⟨by unfold degree; omega, (parameters n d r).order, a.ratB, fun _ => rfl, ?_,
    fun i => ⟨⟨a.z i,rfl⟩,⟨15, by change ((15:ℚ):ℝ) = 15; norm_num⟩⟩, Or.inl rfl⟩
  refine gaussianRat.matrix.add_mem ?_
    (gaussianRat.matrix.sum_mem fun i _ => rat_smul_mem (a.z i) (a.ratB i))
  simpa only [Rat.cast_ofNat] using
    rat_smul_mem (δ := Fin d ⊕ Fin d) (32 : ℚ) gaussianRat.matrix.one_mem

theorem visited_rational (pick : a.Choose) {y : a.Space}
    (hy : Visited (a.searcher pick) (limit n d) a.initial y) :
    y.RationalData (degree n d r) :=
  (a.initial_rational.visited (parameters n d r) pick a.start_le hy).2

/-- Both accepted and rejected candidates have rational comparison operands.
The RAM bound starts with all three operands in memory. -/
theorem trial_test (pick : a.Choose) {y : a.Space}
    (hy : Visited (a.searcher pick) (limit n d) a.initial y)
    {k : ℕ} {t : Bool × a.Space} (ht : t ∈ (a.searcher pick).trials y k) :
    ∃ v w c : ℚ, (v : ℝ) = y.pot ∧ (w : ℝ) = t.2.pot ∧
      (c : ℝ) = (if t.1 then 1 else step k ^ 2 / (500 * (limit n d : ℝ))) ∧
      ((a.searcher pick).test y k t = true ↔ c ≤ v - w) ∧
      RealRAM.Hoare trialTest
        (fun s => s.scalar 0 0 = v ∧ s.scalar 0 1 = w ∧ s.scalar 0 2 = c)
        (fun s => s.scalar 1 0 = if (a.searcher pick).test y k t then 1 else 0) 12 := by
  have s := a.visited_rational pick hy
  obtain ⟨v,hv⟩ := s.potential
  obtain ⟨w,hw⟩ := (s.candidate (parameters n d r) pick ht).potential
  let c : ℚ := if t.1 then 1 else (1 / 2^k)^2 / (500 * limit n d)
  have hc : (c : ℝ) = (if t.1 then 1 else step k ^ 2 / (500 * (limit n d : ℝ))) := by
    simp [c, step, apply_ite Rat.cast]
  have he : (a.searcher pick).test y k t = true ↔ c ≤ v - w := by
    rw [← Rat.cast_le (K := ℝ), Rat.cast_sub, hv, hw, hc]
    exact (certified (parameters n d r) pick).exact_test y k t ht
  refine ⟨v,w,c,hv,hw,hc,he,?_⟩
  simpa only [he] using trialTest_spec v w c

end Input
end MatrixDiscrepancy.Algorithm
