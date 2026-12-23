import Applications.Cut.Nonuniform.Trial.Step

/-! Add the signed contributions of all selected scales for one vertex.
An empty family returns zero after the initial loop test. -/
namespace SC.TrialRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q)
open MatrixAlgorithms.Dense (flat)

variable {n w p q r i j t : ℕ} {s a b : X} {d : Fin n → Fin n → ℚ}
    {v : Fin n → ℚ} {σ : Index d → Bool} {x : Fin n} {u : Index d} {z : ℚ}

def scalar : Prog :=
  .seq (.op (.const 36 (.word 0))) <| .seq (.op (.const 37 (.rational 0)))
    (.loop (belowLength 36 31) step)

def scalarCost (d : Fin n → Fin n → ℚ) :=
  1+(1+((rationalScales d).card*(peak d+2+2)+2))

theorem scalar_spec (h : Inputs s w r q p d v σ) (row : s.regs 35 = .inl x.val) :
    ∃ a, ExecWithin w scalar s a (scalarCost d) ∧ a.regs 37 = .inr (score d v σ x) ∧
      Stable s a 36 ∧ Away s a n := by
  let b := (s.set 36 (.inl 0)).set 37 (.inr 0)
  have zero := exec_word (s := s) (dst := 36) (Nat.two_pow_pos w)
  have k : Stable s b 36 := by
    intro j hj le
    simp [b,Data.set,show j ≠ 36 by omega,show j ≠ 37 by omega]
  have eq : Away s b n := fun _ _ => rfl
  have start : SumAt s w r q p d v σ x 0 b :=
    ⟨k,eq,h.keep (k.cut (by decide)) eq,row,rfl,by simp [b,Data.set,total]⟩
  have fit := h.fit
  obtain ⟨a,run,g⟩ := scan 36 31 (show (rationalScales d).card < 2^w by omega)
    (SumAt s w r q p d v σ x) (fun _ _ h => ⟨h.idx,h.args.count⟩) start
    (fun _ _ h hi => step_spec h hi)
  refine ⟨_,zero.within.seq (exec_zero.within.seq run),?_,g.keep,g.away⟩
  simpa [total,score,← Fin.sum_univ_eq_sum_range] using g.acc

structure Rows (s : X) (w r q p : ℕ) (d : Fin n → Fin n → ℚ) (v : Fin n → ℚ)
    (σ : Index d → Bool) (i : ℕ) (a : X) : Prop where
  keep : Stable s a 35
  args : Inputs a w r q p d v σ
  row : a.regs 35 = .inl i
  done : ∀ x : Fin n, x.val < i → a.mem (p+x.val) = .inr (score d v σ x)
  rest : ∀ j, (j < MeshRAM.keys n ∨ low n ≤ j) → (j < p ∨ p+i ≤ j) → a.mem j = s.mem j

def Apart (d : Fin n → Fin n → ℚ) (r q p : ℕ) :=
  (r+(rationalScales d).card ≤ p ∨ p+n ≤ r) ∧
  (q+(rationalScales d).card ≤ p ∨ p+n ≤ q)

end SC.TrialRAM
