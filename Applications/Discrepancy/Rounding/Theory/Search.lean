import Applications.Discrepancy.Rounding.Theory.Branch
import Applications.Discrepancy.Analysis.Theory.Rounded
import Applications.Discrepancy.Analysis.Theory.Reset
import Applications.Discrepancy.Progress.Theory.Costs

/-!
# Instantiating the finite search with matrix states

The generator skips scales outside the proved comparison radius.
It produces one snapped state or two rounded orientations and recomputes
the largest permitted margin. The test compares actual potentials.
The default choice of a supporting direction is classical.
-/
namespace MatrixDiscrepancy.Algorithm
open Matrix StepCount
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {δ γ : Type} [Fintype δ] [DecidableEq δ] {goal : γ → Prop} {p b : ℕ}

abbrev Selector (δ : Type) [Fintype δ] [DecidableEq δ] (goal : γ → Prop) (p b : ℕ) :=
  ∀ a : State δ goal p b, a.pot ≤ b → a.done = false → a.Branch

def select (q : Budget δ p b) : Selector δ goal p b :=
  fun a hv hd => Classical.choice (a.branch_exists q hv hd)

namespace State
variable (a : State δ goal p b)

def reset : State δ goal p b := a.move _ _ _ a.feas.reset.1

theorem reset_le : a.reset.pot ≤ a.pot := a.feas.reset.2

def next (q : Budget δ p b) (hv : a.pot ≤ b) (k : ℕ)
    (hs : step k ≤ 1 / (2 * (b:ℝ)^9)) (hn : ¬ a.Near k)
    (d : a.Branch) (h u : a.I → ℝ) (hu : ∀ i, |h i| ≤ 1 ∧ |u i| ≤ 1) :
    {y : State δ goal p b //
      let F := trialValue a.A a.M d.X d.U a.x a.r h u
      ∃ f, DiskModel b f ∧ realPath f 0 = a.pot ∧
      deriv (realPath f) 0 = deriv F 0 ∧ deriv (deriv (realPath f)) 0 = deriv (deriv F) 0 ∧
      y.pot = realPath f (step k)} := by
  have room : ∀ i, |a.x i| + step k ≤ 1 := fun i => le_of_not_gt fun e => hn ⟨i,e⟩
  have sz : 4 * (Fintype.card a.I : ℝ) ≤ b := by exact_mod_cast a.size
  have cert := rounded_trial a.feas hv q.lb q.db q.order q.pb sz k hs room d.X d.U h u
    d.hX d.hU d.xnorm d.unorm hu d.aff
  exact ⟨a.move _ _ _ cert.1, cert.2⟩

variable (q : Budget δ p b) (pick : Selector δ goal p b)
open Classical in
def candidates (k : ℕ) : List (Bool × State δ goal p b) :=
  if ok : a.done = false ∧ a.pot ≤ b ∧ step k ≤ 1 / (2 * (b:ℝ)^9) then
    if hn : a.Near k then
      [(true, (a.freeze q ok.2.1 k ok.2.2 hn).val.reset)]
    else
      let d := pick a ok.2.1 ok.1
      let plus := a.next q ok.2.1 k ok.2.2 hn d d.h d.u d.vel
      let minus := a.next q ok.2.1 k ok.2.2 hn d (-d.h) (-d.u)
        (by simpa only [Pi.neg_apply, abs_neg] using d.vel)
      [(false, plus.val.reset), (false, minus.val.reset)]
  else []

theorem count (k : ℕ) : (a.candidates q pick k).length ≤ 2 := by
  unfold candidates
  split
  · split <;> simp
  · simp

end State

variable (q : Budget δ p b) (pick : Selector δ goal p b)

def machine : Machine (State δ goal p b) where
  potential := State.pot
  done := State.done
  trials a k := a.candidates q pick k
  test a k t := decide ((if t.1 then 1 else step k ^ 2 / (500 * (b:ℝ))) ≤ a.pot - t.2.pot)

theorem certified : AnalyticSearch (machine q pick) b where
  large := q.large
  nonneg := State.nonneg
  exact_test _ _ _ _ := decide_eq_true_iff
  models a hd hv k _ hs := by
    have ok : a.done = false ∧ a.pot ≤ b ∧ step k ≤ 1 / (2 * (b:ℝ)^9) := ⟨hd,hv,hs⟩
    unfold Models
    simp only [machine, State.candidates, dite_eq_left ok]
    by_cases hn : a.Near k
    · rw [dite_eq_left hn]
      let c := a.freeze q hv k hs hn
      obtain ⟨f,hf,h0,h1⟩ := c.property
      exact Or.inl ⟨c.val.reset,f, List.mem_cons_self, hf, h0, c.val.reset_le.trans h1⟩
    · rw [dite_eq_right hn]
      let d := pick a hv hd
      let y := a.next q hv k hs hn d d.h d.u d.vel
      let z := a.next q hv k hs hn d (-d.h) (-d.u)
        (by simpa only [Pi.neg_apply, abs_neg] using d.vel)
      obtain ⟨f,hf,h0,h1,h2,h3⟩ := y.property
      obtain ⟨g,hg,g0,g1,g2,g3⟩ := z.property
      have flip := flip_curvature (trialValue a.A a.M d.X d.U a.x a.r d.h d.u)
      rw [a.reverse_path] at g1 g2
      refine Or.inr ⟨y.val.reset, z.val.reset, f, g, List.mem_cons_self,
        List.mem_cons_of_mem _ List.mem_cons_self, hf, hg, h0, g0, ?_, h2.trans_le d.bend,
        (g2.trans flip.2).trans_le d.bend, y.val.reset_le.trans_eq h3, z.val.reset_le.trans_eq g3⟩
      rw [h1,g1]
      exact flip.1

end
end MatrixDiscrepancy.Algorithm
