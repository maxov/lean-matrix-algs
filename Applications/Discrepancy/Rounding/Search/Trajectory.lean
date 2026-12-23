import Applications.Discrepancy.Rounding.Search.Calls

/-! Follow a successful run from any visited state. The count proof
and the executions refer to the same list positions, including all
failed tests before the accepted candidate. -/
namespace MatrixDiscrepancy.StepCount.Halving
open Cslib.GenericRAM
noncomputable section

universe u
variable {α : Type u} {m : Machine α} {x y : α} {B k j n w : ℕ} {q : α → ℚ}

variable {active : α → ℕ} {initial : α}

theorem path {extra : α → ℕ → Prop} {P : ℕ} (a : AnalyticSearch m B) (hw : Width B w)
    (check : ∀ x, active x ≤ B ∧ m.done x = decide (active x = 0))
    (count : ∀ x k, (m.trials x k).length ≤ 2)
    (data : ∀ x, Visited m B initial x → ExactAt m q x)
    (aux : ∀ x, Visited m B initial x → m.done x = false → ∃ t, extra x t ∧ t ≤ P)
    (hv : Visited m B initial x) (hr : run m B n x = some (j,y)) :
    ∃ t, Calls m B q active extra w x y t ∧ t ≤ charge (counts m B n x)+j*P := by
  induction n generalizing x j with
  | zero =>
    obtain ⟨t,endCheck,ht⟩ := stopping hw.fit.1 ((check x).1.trans_lt hw.fit.2)
    rw [← (check x).2] at endCheck
    cases hd : m.done x <;> simp [run,hd] at hr
    obtain ⟨rfl,rfl⟩ := hr
    rw [hd] at endCheck
    exact ⟨_,.done endCheck,ht.trans (by simp [charge,counts])⟩
  | succ n ih =>
    obtain ⟨t,endCheck,ht⟩ := stopping hw.fit.1 ((check x).1.trans_lt hw.fit.2)
    rw [← (check x).2] at endCheck
    cases hd : m.done x with
    | true =>
      simp [run,hd] at hr
      obtain ⟨rfl,rfl⟩ := hr
      rw [hd] at endCheck
      exact ⟨_,.done endCheck,by simp [counts,hd,charge]; omega⟩
    | false =>
      rw [hd] at endCheck
      cases hs : search m B x with
      | none => simp [run,hd,hs] at hr
      | some result =>
        obtain ⟨k,b,z⟩ := result
        simp only [run,hd,Bool.false_eq_true,ite_false,hs] at hr
        obtain ⟨⟨l,u⟩,hu,he⟩ := Option.map_eq_some_iff.mp hr
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        obtain ⟨r,tail,tr⟩ := ih (hv.next hd hs) hu
        obtain ⟨i,d,call,decode,td⟩ := select_run (data _ hv) a (count x) hw
        obtain ⟨price,extraRun,le⟩ := aux x hv hd
        refine ⟨_,.next endCheck extraRun (data _ hv) call (decode.trans hs) tail,?_⟩
        unfold charge at tr ⊢
        simp only [counts,hd,Bool.false_eq_true,ite_false,hs,Nat.succ_mul]
        omega

theorem charge_bound (h : ∀ x k, (m.trials x k).length ≤ 2)
    (hr : run m B n x = some (j,y)) :
    charge (counts m B n x) ≤ 29*(j+1)+41*(j*(depth B-1)) := by
  obtain ⟨hc,hs,ht,hl⟩ := counts_bound m x B h hr
  unfold charge
  omega

end
end MatrixDiscrepancy.StepCount.Halving
