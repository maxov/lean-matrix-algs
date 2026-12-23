import Applications.Discrepancy.Projection.Basis.Step

/-! The loop keeps a reverse-recursion prefix, its membership bits
and the caller's remaining memory. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM
open MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p b w i j k : ℕ} {J : Matrix (Fin n) (Fin d) ℚ} {u : Fin n}
    {S : Finset (Fin n)} {s t a : X}

def step : Prog := .seq attempt record
def loop : Prog := .loop (belowLength 34 26) step
def loopCost (n d : ℕ) := n*(attemptCost n d+3+2)+2

structure Prefix (s : X) (w p b : ℕ) (J : Matrix (Fin n) (Fin d) ℚ) (i : ℕ) (t : X) : Prop where
  head : Header t p b n d
  cur : Cursor t b n d i (basis J i).card
  rows : Packed t w b J (basis J i)
  flags : ∀ v : Fin n, v.val < i → t.mem (b+1+v.val) = .inr (mask (basis J i) v)
  other : ∀ j, j < b+1 ∨ free b n d ≤ j → t.mem j = s.mem j

theorem step_spec (l : Layout w p b n d) (mat : ArrayAt s w p (flat J))
    (h : Prefix s w p b J i a) (hi : i < n) :
    ∃ t, ExecWithin w step a t (attemptCost n d+3) ∧ Prefix s w p b J (i+1) t := by
  let u : Fin n := ⟨i,hi⟩
  have input : ArrayAt a w p (flat J) :=
    ⟨mat.fit,fun v => (h.other _ (Or.inl (by have := l.sep; omega))).trans (mat.cell v)⟩
  obtain ⟨v,check,head,cur,rows,out,away⟩ := attempt_spec (u := u) l h.head h.cur input h.rows
  obtain ⟨t,write,h₁,c₁,bit,keep⟩ := record_spec l head cur out
  refine ⟨t,check.seq write.within,h₁,c₁,⟨rows.fit,?_⟩,?_,?_⟩
  · intro j
    exact (keep _ (by unfold start; omega)).trans (rows.cell j)
  · intro x hx
    by_cases e : x = u
    · subst x; exact bit
    have lt : x < u := by
      have : x.val ≠ i := fun z => e (Fin.ext z)
      change x.val < i
      omega
    change t.mem (b+1+x.val) = .inr (mask (basis J (u.val+1)) x)
    rw [mask_keep J lt]
    exact (keep _ (by omega)).trans ((away _ (Or.inl (by unfold start; omega))).trans (h.flags x lt))
  · intro j hj
    have le : start b n ≤ free b n d := by unfold free workBase; omega
    exact (keep _ (by unfold start at le; omega)).trans
      ((away _ (by unfold start; omega)).trans (h.other j hj))

theorem loop_spec (l : Layout w p b n d) (h : Header s p b n d)
    (c : Cursor s b n d 0 0) (mat : ArrayAt s w p (flat J)) :
    ∃ t, ExecWithin w loop s t (loopCost n d) ∧ Prefix s w p b J n t := by
  have init : Prefix s w p b J 0 s := by
    refine ⟨h,?_,?_,fun _ hi => False.elim (by omega),fun _ _ => rfl⟩
    · simpa only [basis_zero,Finset.card_empty] using c
    · refine ⟨(l.rank _).sep.trans_lt l.fit,?_⟩
      intro v
      have := v.isLt
      simp [basis_zero] at this
  exact scan 34 26 l.rows (Prefix s w p b J) (fun _ _ g => ⟨g.cur.idx,g.head.rows⟩)
    init (fun _ _ g hi => step_spec l mat g hi)

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM
