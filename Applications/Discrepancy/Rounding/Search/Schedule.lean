import Applications.Discrepancy.Rounding.Search.Index

/-! Compare all levels in increasing exponent order. The returned
index recovers the chosen state itself. The charged prefix is exactly
the one counted by the original recurrence. -/
namespace MatrixDiscrepancy.StepCount.Halving
open Cslib.GenericRAM
noncomputable section

universe u
variable {α : Type u} {m : Machine α} {x y : α} {B k j n w : ℕ} {q : α → ℚ}

def schedule (m : Machine α) (q : α → ℚ) (x : α) (ks : List ℕ) : List Level :=
  ks.map (fun k => (m.trials x k).map (entry q))

theorem agrees (h : ExactAt m q x) (a : AnalyticSearch m B) (n k : ℕ) :
    let ks := List.range' k n
    let r := scan B (q x) k (schedule m q x ks)
    decode m x r.answer = ks.findSome? (attempt m x) ∧
      r.levels = (sweep m x ks).scales ∧ r.tests = (sweep m x ks).tested := by
  induction n generalizing k with
  | zero => simp [schedule,scan,decode,sweep]
  | succ n ih =>
    have eq := quoted_tests (m.trials x k) (h.test a)
    specialize ih (k+1)
    have first : schedule m q x (List.range' k (n+1)) =
        (m.trials x k).map (entry q) :: schedule m q x (List.range' (k+1) n) := rfl
    dsimp only
    rw [first, List.range'_succ,scan,List.findSome?_cons,sweep]
    cases e : (m.trials x k).find? (m.test x k) with
    | none =>
      simp only [eq.1,eq.2,attempt,e,Option.map_none,Option.isSome_none,
        Bool.false_eq_true,ite_false]
      exact ⟨ih.1,congrArg (·+1) ih.2.1,by rw [ih.2.2,add_comm]⟩
    | some t =>
      obtain ⟨pos,idx⟩ := at_test m x k _ e
      simp only [eq.1,eq.2,attempt,e,Option.map_some,Option.isSome_some,ite_true]
      simp [decode,pos.ne',idx]

def request (m : Machine α) (B : ℕ) (q : α → ℚ) (x : α) : Request :=
  (B,q x,schedule m q x (List.range' 2 (depth B-1)))

theorem length_bound (count : ∀ k, (m.trials x k).length ≤ 2) (ks : List ℕ) :
    (rows (schedule m q x ks)).length ≤ 5*ks.length := by
  induction ks with
  | nil => exact le_rfl
  | cons k ks ih =>
    have first : schedule m q x (k::ks) = (m.trials x k).map (entry q) :: schedule m q x ks := rfl
    rw [first,row,List.length_cons,List.length_append,cells_length,List.length_map,List.length_cons]
    have := count k
    omega

end
end MatrixDiscrepancy.StepCount.Halving
