import Applications.Discrepancy.Projection.Columns.Program

/-! Frontier function complexity and a separate bound through halt
that retains the data-dependent early exit. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns
open Matrix MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p q r w b i j k : ℕ} {s t a : X}
    {J : Matrix (Fin n) (Fin d) ℚ} {v : Fin d → ℚ}
    {E P : Matrix (Fin d) (Fin d) ℚ} {c : Fin d}

def size (n d : ℕ) := units n d + d^3

theorem bound (x : Problem) : budget x+1 ≤ 700*(size x.n x.d+1) := by
  let z := scanColumns x.J x.weights x.E
  have le : z.2 ≤ x.d := scanColumns_count _ _ _
  have ll := length_le z.1
  have rows := projectCost_le (d := x.d) (card_le (select x.J).1)
  change cost x.n x.d (rowCount x.J) z.2 (length z.1)+1 ≤ _
  apply le_trans (b := cost x.n x.d x.n x.d x.d+1)
  · unfold cost runCost loopTime normTime
    gcongr
  · unfold cost runCost loopTime normTime attemptTime evalCost formsCost sqCost
      mulCost MatrixAlgorithms.Rational.productTime size
    have h := projectBound x.n x.d
    unfold projectBudget units at h
    unfold units
    ring_nf at h ⊢
    omega

theorem room (J : Matrix (Fin n) (Fin d) ℚ) (hw : Cslib.WordRAM.logWidth 12 (size n d) ≤ w) :
    Capacity w (base n d) n d ∧ Space w (matrixBase (base n d) J) n d := by
  have small : Cslib.WordRAM.logWidth 11 (units n d) ≤ w :=
    (Nat.mul_le_mul (by decide : 11 ≤ 12) (Nat.add_le_add_right
      (Nat.log_mono_right (b := 2) (Nat.le_add_right (units n d) (d^3))) 1)).trans hw
  have cap := capacity (b := base n d) small (by unfold base energyBase; omega) le_rfl
  have hw' : Cslib.WordRAM.logWidth 8 (size n d) ≤ w-1 := by
    unfold Cslib.WordRAM.logWidth at *
    omega
  have h := (space_of_width hw').2
  have upper : 32*size n d+30 < 2^w := by
    have h₁ := (space_of_width hw').1
    have eq : 2^w = 2^(w-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    omega
  have maxAddr : endPtr (matrixPtr (workBase (base n d) n d) n d) n d < 2^w := by
    unfold endPtr resultBase ep jp matrixPtr prodPtr invPtr gramPtr workBase start base
      energyBase afterRows src
    unfold size units at upper
    ring_nf at upper ⊢
    omega
  refine ⟨cap,?_,?_,cap.layout.rows,?_,?_⟩
  · unfold matrixBase matrixPtr prodPtr invPtr gramPtr workBase start
    omega
  · apply lt_of_le_of_lt _ maxAddr
    have le : rowCount J ≤ n := card_le _
    unfold matrixBase endPtr resultBase ep jp matrixPtr prodPtr invPtr gramPtr
    gcongr
  all_goals
    unfold size units at upper
    ring_nf at upper ⊢
    omega

theorem pc : program.size < 2^12 := by decide

theorem work : UniformComputableInOLogWord input encoding result
    (fun x => size x.n x.d) (·+1) := by
  apply realizes.work (by decide) pc (by decide : 0 < 700)
  · exact fun x _ hw _ => ⟨rfl,State.outputsSlice_initList _ _ rfl,room x.J hw⟩
  · exact bound

theorem execute (x : Problem) (hw : Cslib.WordRAM.logWidth 12 (size x.n x.d) ≤ w) :
    ∃ t, ExecutesSlice w (program.program 41) (.initList (.inl 0) (input.encode x))
      (encoding.encode (result x)) t ∧ t ≤ budget x+1 :=
  realizes.executesSlice (a := x) (s := (State.initList (M := Q) (.inl 0) (input.encode x)).data)
    ⟨rfl,State.outputsSlice_initList _ _ rfl,room x.J hw⟩
    (pc.trans_le (Nat.pow_le_pow_right (by decide)
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hw)))

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns
