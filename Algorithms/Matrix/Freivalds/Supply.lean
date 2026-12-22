import Algorithms.Matrix.Freivalds.Law
import Algorithms.Machine.Randomness.Sampling.SharedTape

/-! Freivalds on a shared word buffer. The supplier runs first and fills
the entire tape. Early stopping saves arithmetic and tape reads only. -/
namespace MatrixAlgorithms.Freivalds
noncomputable section
open Cslib GenericRAM GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped ENNReal
variable {n k w : ℕ} {s : WordRAM.Data 7} (A B C : Dense.Mat n n)

def prefixCells (k : ℕ) : List (ℕ ⊕ ℝ) :=
  .inl n :: .inl k :: (Operator.rows.cells A ++ (Operator.rows.cells B ++ Operator.rows.cells C))

def decision (k : ℕ) (cfg : WordRAM.RandCfg 7) :=
  accepts A B C k (Tape.observe (k*n) cfg)

def budget (k : ℕ) (cfg : WordRAM.RandCfg 7) :=
  rounds A B C k (Tape.observe (k*n) cfg) * fee n + 20 + (6*(k*n)+7)

/-- The producer halts on every path with at most kn one-bit queries.
The consumer starts on the same words and returns a Boolean through halt.
The two budgets count both halts. -/
theorem supplied (zero : s.regs 0 = 0) (size : s.mem 0 = k*n)
    (hw : WordRAM.logWidth 8 (n*n+n+k+k*n+1) ≤ w) :
    (Tape.run w (k*n) s).IsQueryBounded (k*n) ∧
    OracleComp.QueriesSatisfy (· = 1) (Tape.run w (k*n) s) ∧
    (∀ cfg ∈ (Tape.run w (k*n) s).support, ∃ t, cfg = .halted 0 t ∧ Tape.filled s (k*n) t ∧
      ∃ j, ExecutesSlice (M := real) w (program.program 18)
        ⟨0,Tape.shared (prefixCells A B C k) t⟩ (encBool.encode (decision A B C k cfg)) j ∧
        j + (6*(k*n)+7) ≤ budget A B C k cfg ∧
        budget A B C k cfg ≤ k * fee n + 20 + (6*(k*n)+7)) ∧
    (A * B = C → ∀ cfg, decision A B C k cfg = true) ∧
    (A * B ≠ C → (Tape.run w (k*n) s).eval.map (decision A B C k) true ≤ (1/2 : ℝ≥0∞)^k) := by
  have fits : WordRAM.Fits w (1+k*n) := by
    have := (space_of_width hw).2
    unfold WordRAM.Fits
    omega
  obtain ⟨bits,queries,-⟩ := Tape.supply zero size fits
  refine ⟨bits,queries,?_,fun eq _ => complete A B C eq k _,?_⟩
  · intro cfg hc
    obtain ⟨t,halt,filled,len,data⟩ := Tape.delivered (r := 24) (prefixCells A B C k) zero size fits hc
    let x : Input := ⟨n,k,A,B,C,Tape.observe (k*n) cfg,by rw [len]⟩
    have wide : WordRAM.logWidth 8 (volume x) ≤ w := by simp only [volume,x,len,hw]
    have ok : ready w x (Tape.shared (prefixCells A B C k) t) := by
      refine ⟨rfl,?_,(init wide).2.2⟩
      change OutputsSlice _ _ (.inl n :: .inl k :: (Operator.rows.cells A ++
        (Operator.rows.cells B ++ (Operator.rows.cells C ++
          (encList encBool : ValueEncoding real (List Bool)).encode (Tape.observe (k*n) cfg)))))
      simpa only [prefixCells,List.cons_append,List.append_assoc] using data
    obtain ⟨_,⟨j,time,exec⟩,out,-⟩ := measured ok
    have pc := lt_of_lt_of_le (by decide : program.size < 2^8)
      (Nat.pow_le_pow_right (by decide) (space_of_width hw).1)
    refine ⟨t,halt,filled,j+1,out.halt exec pc,?_,?_⟩
    · exact Nat.add_le_add_right (Nat.succ_le_succ time) _
    · exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ (cap x).1) _) _
  · intro ne
    have h := sound A B C ne (Tape.fair zero size fits) (le_refl (k*n))
    rw [Tape.samples,ProbComp.eval_map,PMF.map_comp] at h
    exact h

theorem expected_supplied (ne : A * B ≠ C) (zero : s.regs 0 = 0) (size : s.mem 0 = k*n)
    (hw : WordRAM.logWidth 8 (n*n+n+k+k*n+1) ≤ w) :
    (Tape.run w (k*n) s).expect (fun cfg => ↑(budget A B C k cfg)) ≤
      2 * (fee n : ℝ≥0∞) + 20 + ↑(6*(k*n)+7) := by
  have fits : WordRAM.Fits w (1+k*n) := by
    have := (space_of_width hw).2
    unfold WordRAM.Fits
    omega
  have h := (expected A B C ne (Tape.fair zero size fits) (le_refl (k*n))).2
  rw [Tape.samples,ProbComp.expect_map] at h
  unfold budget
  simp only [Nat.cast_add,ProbComp.expect_add_const] at *
  exact add_le_add h le_rfl

end
end MatrixAlgorithms.Freivalds
