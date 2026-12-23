import Applications.Discrepancy.Rounding.Search.Stop

/-! Charge one assembled stopping check per state and one assembled
search per update. The candidate and potential routines are external
to these calls, as in the operation counts. -/
namespace MatrixDiscrepancy.StepCount.Halving
open Cslib.GenericRAM
noncomputable section

universe u
variable {α : Type u} {m : Machine α} {x y : α} {B k j n w : ℕ} {q : α → ℚ}

def capacity (B : ℕ) := B+3+5*(depth B-1)
def Width (B w : ℕ) := Cslib.WordRAM.logWidth 7 (capacity B) ≤ w

theorem Width.fit (hw : Width B w) : 3 ≤ w ∧ B < 2^w := by
  have le : 7 ≤ w := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hw
  have size := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (capacity B)
  have h := size.trans_le (Nat.pow_le_pow_right (by decide)
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 7)).trans hw))
  unfold capacity at h
  exact ⟨by omega,by omega⟩

def StopRun (w n : ℕ) (b : Bool) (t : ℕ) :=
  ExecutesSlice w (empty.program 0) (.initList (.inl 0) (countEnc.encode n))
    (boolEnc.encode b) t

def SelectRun (w : ℕ) (a : Request) (z : ℕ × ℕ) (t : ℕ) :=
  ExecutesSlice w (program.program 0) (.initList (.inl 0) (input.encode a))
    (output.encode z) t

theorem select_run (h : ExactAt m q x) (a : AnalyticSearch m B)
    (count : ∀ k, (m.trials x k).length ≤ 2) (hw : Width B w) :
    let u := sweep m x (List.range' 2 (depth B-1))
    ∃ z t, SelectRun w (request m B q x) z t ∧ decode m x z = search m B x ∧
      t ≤ 23+11*u.scales+15*u.tested := by
  have len := length_bound (q := q) count (List.range' 2 (depth B-1))
  rw [List.length_range'] at len
  have le : extent (request m B q x) ≤ capacity B := Nat.add_le_add_left len _
  obtain ⟨t,go,ht⟩ := execute (request m B q x)
    ((Cslib.WordRAM.logWidth_mono le_rfl le).trans hw)
  obtain ⟨eq,scales,trials⟩ := agrees h a (depth B-1) 2
  exact ⟨_,_,go,eq,by rw [← scales,← trials]; exact ht⟩

/-- A sequence of Frontier executions indexed by its instruction budget, with each successor identified by the machine's returned pair. -/
inductive Calls (m : Machine α) (B : ℕ) (q : α → ℚ) (active : α → ℕ)
    (extra : α → ℕ → Prop) (w : ℕ) :
    α → α → ℕ → Prop where
  | done {x t} (check : StopRun w (active x) true t) : Calls m B q active extra w x x t
  | next {x y z k b i t u r d} (check : StopRun w (active x) false t)
      (paid : extra x d) (exactData : ExactAt m q x) (call : SelectRun w (request m B q x) i u)
      (picked : decode m x i = some (k,b,y)) (tail : Calls m B q active extra w y z r) :
      Calls m B q active extra w x z (t+d+u+r)

def charge (u : Usage) := 29*u.checks+11*u.scales+15*u.tested

end
end MatrixDiscrepancy.StepCount.Halving
