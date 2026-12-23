import Applications.Cut.Nonuniform.Radius.Step

/-! One minimum search scans the raw distance cells once. -/
namespace SC.Radii
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open MatrixAlgorithms.Dense

variable {n i j p w r : ℕ} {s a b : Scores.State} {d : Fin n → Fin n → ℚ} {lo z q : ℚ}

def search : Block :=
  .seq (.op (.const 3 (.word 0))) <| .seq (.op (.const 10 (.rational 0)))
    (.loop (belowLength 3 2) visit)

def searchCost (n : ℕ) := 1+(1+(n*n*(10+2)+2))

theorem search_spec (h : DataAt s w p d) (cut : s.regs 9 = .inr lo) :
    ∃ a, ExecWithin w search s a (searchCost n) ∧
      a.regs 10 = .inr (best (options d lo (n*n))) ∧ Frame {3,10,11} ∅ s a := by
  let I (j : ℕ) (a : Scores.State) := DataAt a w p d ∧ a.regs 3 = .inl j ∧
    a.regs 9 = .inr lo ∧ a.regs 10 = .inr (best (options d lo j))
  let b := (s.set 3 (.inl 0)).set 10 (.inr 0)
  have start : Exec (M := Q) w (.seq (.op (.const 3 (.word 0))) (.op (.const 10 (.rational 0)))) s b 2 :=
    (exec_word (Nat.two_pow_pos w)).seq exec_zero
  have init : I 0 b := by
    refine ⟨h.keep (Frame.scratch start.within _ (by decide)),rfl,cut,?_⟩
    simp [options,best,b,Data.set]
  have step (j : ℕ) (a : Scores.State) (g : I j a) (hj : j < n*n) :
      ∃ e, ExecWithin w visit a e 10 ∧ I (j+1) e := by
    obtain ⟨e,run,idx,out⟩ := visit_spec ⟨j,hj⟩ g.1 g.2.2.1 g.2.1 g.2.2.2
    have f := Frame.scratch run {3,10,11} (by decide)
    exact ⟨e,run,g.1.keep f,idx,(f.reg 9 (by decide)).trans g.2.2.1,out⟩
  have fit := h.mat.fit
  obtain ⟨a,run,done⟩ := scan 3 2 (show n*n < 2^w by omega) I
    (fun _ _ h => ⟨h.2.1,h.1.len⟩) init step
  have all : ExecWithin w search s a (searchCost n) :=
    (exec_word (Nat.two_pow_pos w)).within.seq (exec_zero.within.seq run)
  exact ⟨a,all,done.2.2.2,Frame.scratch all _ (by decide)⟩

structure Progress (s a : Scores.State) (w p r : ℕ) (d : Fin n → Fin n → ℚ) (i : ℕ) : Prop where
  data : DataAt a w p d
  dst : a.regs 5 = .inl r
  eight : a.regs 7 = .inr 8
  count : a.regs 12 = .inl i
  le : i ≤ (rationalScales d).card
  sent : ∀ u : Fin (rationalScales d).card, u.val < i → a.mem (r+u.val) = .inr (atRank d u)
  other : ∀ j, j < r ∨ r+i ≤ j → a.mem j = s.mem j
  found : ∃ lo, Cursor d i lo ∧ a.regs 10 = .inr (best (options d lo (n*n)))

theorem Progress.more (h : Progress s a w p r d i) (hi : i < (rationalScales d).card) :
    a.regs 10 = .inr (atRank d ⟨i,hi⟩) := by
  obtain ⟨lo,cur,val⟩ := h.found
  rwa [first cur hi] at val

theorem Progress.stop (h : Progress s a w p r d (rationalScales d).card) :
    a.regs 10 = .inr 0 := by
  obtain ⟨lo,cur,val⟩ := h.found
  rwa [last cur] at val

end SC.Radii
