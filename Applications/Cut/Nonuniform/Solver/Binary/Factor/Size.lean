import Applications.Cut.Nonuniform.Solver.Binary.Factor.Rows

/-! Bound the live elimination table and saved pivot rows. The existing
minor estimates for the PSD separator apply to every prefix, including
at negative or singular pivots on arbitrary rational inputs. -/
namespace SC.Solver.Factor
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM MatrixAlgorithms.Rational
  MatrixAlgorithms.PSD MatrixAlgorithms.PSD.Binary
open scoped RatTable

abbrev encPivot := encProd (encList encRat) encUnary
abbrev encState := encProd RatTable.enc (encList encPivot)

variable {T : RatTable} {s : State} {steps : List ℕ}

def Safe (T : RatTable) (steps : List ℕ) (s : State) :=
  Binary.Valid T steps (s.1,steps.length) ∧ s.2.length = steps.length ∧
    ∀ p ∈ s.2, (encPivot p).length ≤ limit T

theorem safe_start (T : RatTable) : Safe T [] (initial T,[]) :=
  ⟨start T,rfl,by simp⟩

private theorem row_le (M : RatTable) (i : ℕ) :
    (encList encRat (M.rows.getD i [])).length ≤ (RatTable.enc M).length := by
  by_cases h : i < M.rows.length
  · rw [List.getD_eq_getElem _ _ h]
    refine (length_le_encList_of_mem (encList encRat) (List.getElem_mem h)).trans ?_
    rw [RatTable.enc_apply,length_encProd,length_encProd]
    dsimp only
    omega
  rw [List.getD_eq_default _ _ (not_lt.mp h)]
  exact Nat.zero_le _

theorem Safe.next (h : Safe T steps s) (a : ℕ)
    (pre : steps ++ [a] <+: List.range T.numRows) :
    Safe T (steps ++ [a]) (step s a) := by
  obtain ⟨live,len,all⟩ := h
  have now := live.size ((show steps <+: steps ++ [a] from ⟨_,rfl⟩).trans pre)
  have eq : a = steps.length := by
    have hh := pre.getElem (i := steps.length) (by simp)
    rw [List.getElem_append_right le_rfl,List.getElem_range] at hh
    simpa using hh
  refine ⟨?_,by simp [step,len],?_⟩
  · obtain ⟨_,Q,tabEq,sym,ctrl⟩ := live
    have lt := pre.length_le
    rw [List.length_append,List.length_range,List.length_singleton] at lt
    have rem : T.numRows - steps.length = T.numRows - (steps ++ [a]).length + 1 := by
      simp only [List.length_append,List.length_singleton]
      omega
    rw [rem] at ctrl
    let i : Fin T.numRows := ⟨a,by omega⟩
    refine ⟨le_rfl,_,?_,residual_symm sym (.inl i),controlled_residual ctrl sym i⟩
    exact (congrArg (fun M => update M a) tabEq).trans (update_eq Q i)
  · intro p mem
    rcases List.mem_cons.mp mem with rfl|old
    · simp only [cursorEnc,length_encProd] at now
      rw [encPivot,length_encProd]
      simp only [eq]
      have bound := row_le s.1 steps.length
      omega
    · exact all p old

def budget (T : RatTable) := 2*limit T+1 + T.numRows*(2*limit T+1)

theorem Safe.length (h : Safe T steps s) (pre : steps <+: List.range T.numRows) :
    (encState s).length ≤ budget T := by
  have now := h.1.size pre
  simp only [cursorEnc,length_encProd] at now
  have rows := length_encList_le encPivot s.2 h.2.2
  have bound : s.2.length ≤ T.numRows := by simpa [h.2.1] using pre.length_le
  rw [encState,length_encProd,budget]
  exact Nat.add_le_add (by omega) (rows.trans (Nat.mul_le_mul_right _ bound))

theorem budget_poly : PolyBounded (fun T => (RatTable.enc T).length) budget := by
  have h := limit_poly
  have rows := (show ComputableInPolyTime (fun T : RatTable => T.numRows)
    RatTable.enc encUnary by polytime).polyBounded
  change PolyBounded _ (fun T => budget T)
  unfold budget
  growth_poly

end SC.Solver.Factor
