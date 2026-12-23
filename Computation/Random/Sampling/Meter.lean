module
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Languages.Probabilistic.ExpectReal

/-! Count actual requests on an adaptive probabilistic program. The
counter is observational and does not affect the query tree. -/
@[expose] public section
namespace RAMLib.Meter
open Cslib
variable {α : Type} {n : ℕ}

def record : ProbComp α → ℕ → ProbComp (α × ℕ)
  | .pure x, j => .pure (x,j)
  | .liftBind q next, j => .liftBind q (fun a => record (next a) (j+1))

theorem erase (m : ProbComp α) (j : ℕ) : Prod.fst <$> record m j = m := by
  induction m generalizing j with
  | pure => rfl
  | liftBind q f ih =>
    change PFunctor.FreeM.liftBind q (fun a => Prod.fst <$> record (f a) (j+1)) = _
    simp only [ih]

theorem bounded {m : ProbComp α} (h : m.IsQueryBounded n) (j : ℕ) :
    ∀ z ∈ (record m j).support, z.2 ≤ j + n := by
  induction h generalizing j with
  | pure x n =>
    intro z hz
    have eq : z = (x,j) := hz
    simp [eq]
  | liftBind q f n _ ih =>
    intro z hz
    change z ∈ OracleComp.support (PFunctor.FreeM.liftBind q (fun a => record (f a) (j+1)) : ProbComp _) at hz
    simp [OracleComp.support,OracleComp.supportWith] at hz
    obtain ⟨a,ha⟩ := hz
    have := ih a (j+1) z ha
    omega

theorem expected {m : ProbComp α} (h : m.IsQueryBounded n) :
    (record m 0).expectReal (fun a => (a.2 : ℝ)) ≤ (n : ℝ) := by
  refine le_trans (b := (record m 0).expectReal (fun _ => (n:ℝ)))
    (ProbComp.expectReal_mono_on_support ?_) (ProbComp.expectReal_const ..).le
  intro z hz
  exact Nat.cast_le.mpr ((bounded h 0 z hz).trans_eq (Nat.zero_add _))

end RAMLib.Meter
