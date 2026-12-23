import Applications.Discrepancy.Rounding.Halving.Work
import Applications.Discrepancy.Rounding.Theory.Trajectory

/-! Relate a position in a rational array to the original first
successful candidate, even if several candidates have equal potential. -/
namespace MatrixDiscrepancy.StepCount.Halving
open Cslib.GenericRAM
noncomputable section

universe u
variable {α : Type u} {m : Machine α} {x y : α} {B k j n w : ℕ} {q : α → ℚ}

def entry (q : α → ℚ) (t : Bool × α) : Trial := (t.1,q t.2)

def decode (m : Machine α) (x : α) (z : ℕ × ℕ) :=
  if z.2 = 0 then none else (m.trials x z.1)[z.2-1]?.map (fun a => (z.1,a))

theorem at_test (m : Machine α) (x : α) (k : ℕ) (l : List (Bool × α))
    {t : Bool × α} (h : l.find? (m.test x k) = some t) :
    0 < tests m x k l ∧ l[tests m x k l-1]? = some t := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    cases e : m.test x k a with
    | true =>
      simp [e] at h
      subst a; simp [tests,e]
    | false =>
      simp [e] at h
      obtain ⟨pos,eq⟩ := ih h
      rw [tests,ite_eq_right (by simp [e]),Nat.add_sub_cancel]
      exact ⟨Nat.succ_pos _,by rw [← Nat.sub_add_cancel pos,List.getElem?_cons_succ]; exact eq⟩

theorem quoted_tests (l : List (Bool × α))
    (eq : ∀ t ∈ l, passes B k (q x) (entry q t) = m.test x k t) :
    used (passes B k (q x)) (l.map (entry q)) = tests m x k l ∧
      (l.map (entry q)).find? (passes B k (q x)) = (l.find? (m.test x k)).map (entry q) := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons a l ih =>
    obtain ⟨u,z⟩ := ih (fun t h => eq t (List.mem_cons_of_mem _ h))
    cases test : m.test x k a <;>
      simp [used,tests,eq a List.mem_cons_self,test,u,z]

structure ExactAt (m : Machine α) (q : α → ℚ) (x : α) : Prop where
  here : (q x : ℝ) = m.potential x
  listed : ∀ k t, t ∈ m.trials x k → (q t.2 : ℝ) = m.potential t.2

theorem ExactAt.test (h : ExactAt m q x) (a : AnalyticSearch m B)
    (t : Bool × α) (ht : t ∈ m.trials x k) :
    passes B k (q x) (entry q t) = m.test x k t := by
  apply Bool.eq_iff_iff.mpr
  rw [a.exact_test x k t ht,passes,decide_eq_true_iff,← Rat.cast_le (K := ℝ)]
  simp [entry,decrease,step,apply_ite Rat.cast,h.here,h.listed k t ht]

end
end MatrixDiscrepancy.StepCount.Halving
