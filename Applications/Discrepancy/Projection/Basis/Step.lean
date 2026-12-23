import Applications.Discrepancy.Projection.Basis.Update

/-! A candidate is committed exactly on acceptance. Rejection retains
the previous length and the contents of every accepted row. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM
open MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p b w i j k : ℕ} {J : Matrix (Fin n) (Fin d) ℚ} {u : Fin n}
    {S : Finset (Fin n)} {s t a : X}

def attempt : Prog := .seq pack (.seq rank accept)

def attemptCost (n d : ℕ) := 1+(1+(1+(d*7+2)))+(6+rankTime n d+4)

theorem attempt_spec (l : Layout w p b n d) (h : Header s p b n d)
    (cur : Cursor s b n d u.val (basis J u.val).card) (mat : ArrayAt s w p (flat J))
    (old : Packed s w b J (basis J u.val)) :
    ∃ t, ExecWithin w attempt s t (attemptCost n d) ∧ Header t p b n d ∧
      Cursor t b n d u.val (basis J (u.val+1)).card ∧ Packed t w b J (basis J (u.val+1)) ∧
      t.regs 7 = .inr (mask (basis J (u.val+1)) u) ∧
      ∀ j, j < start b n ∨ free b n d ≤ j → t.mem j = s.mem j := by
  let S := basis J u.val
  let T := insert u S
  obtain ⟨a,copy,r₁,m₁,prev,all⟩ := pack_spec l h cur (before J u) mat old
  have ha := h.keep (t := a) (fun r hr _ => r₁ r hr)
  obtain ⟨v,decideRank,r₂,m₂,result⟩ := rank_spec l ha (cur.keep r₁) (before J u) all
  have hv := ha.keep (t := v) (fun r hr _ => r₂ r hr)
  obtain ⟨t,move,cursor,keep⟩ := accept_spec l hv ((cur.keep r₁).keep r₂) result
  have mono : rankTime T.card d ≤ rankTime n d := by
    have := card_le T
    unfold rankTime formTime Elimination.invTime
    gcongr
  have dst : start b n+S.card*d+d ≤ workBase b n d := by
    have le := (l.rank T).sep
    rw [show T.card = S.card+1 from (before J u).card,Nat.succ_mul,← Nat.add_assoc] at le
    exact le
  have bounds : workBase b n d+gramSpace T.card d ≤ free b n d := by
    have := card_le T
    unfold free gramSpace Elimination.scratch
    gcongr
  refine ⟨t,(copy.within.seq (decideRank.within.seq move)).mono (by unfold attemptCost; unfold T S at mono; omega),
    hv.keep (fun r hr _ => keep.reg r (by simp; omega)),cursor,?_,?_,?_⟩
  · rw [basis_next]
    split
    · exact (m₂.array all (Or.inl (l.rank T).sep)).keep keep.mem_eq
    · exact (m₂.array prev (Or.inl (l.rank S).sep)).keep keep.mem_eq
  · rw [mask_next]
    exact (keep.reg 7 (by decide)).trans result
  · intro j hj
    have le : start b n ≤ workBase b n d := Nat.le_add_right ..
    exact (congrFun keep.mem_eq j).trans ((m₂ j (by unfold T S at bounds; omega)).trans
      (m₁ j (by unfold S at dst; omega)))

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM
