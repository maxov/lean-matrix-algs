import MatrixAlgorithms.MedianWork
import UniformCut.MatchTurn

/-! The probe table is an intermediate result of the walk solves.
The batch program computes the very same upper medians as measured replay. -/
namespace UniformCut.Metered
open MatrixAlgorithms Tournament Work Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

variable {n m w q h : ℕ}

def samples (q : ℕ) (a : Fin m → ℕ → ℝ) : Dense.Table :=
  ⟨m,q,Matrix.of fun e j => a e j.val⟩

theorem sample_row (a : Fin m → ℕ → ℝ) (q : ℕ) (e : Fin m) :
    List.ofFn ((samples q a).A e) = (List.range q).map (a e) := by
  apply List.ext_getElem
  · simp [samples]
  intro i hi hi'
  simp [samples]

theorem batch_eq (a : Fin m → ℕ → ℝ) (room : q ≤ 2^h) :
    Tournament.medians (samples q a).A = (batch q h (List.finRange m) a).1 := by
  funext e
  rw [Tournament.medians,sample_row]
  have le : ((List.range q).map (a e)).length ≤ 2^h := by simpa
  simp only [batch,SweepScan.medianMeter,(SweepScan.sortMeter_spec _ _ _ le).1]
  rfl

theorem batch_time (a : Fin m → ℕ → ℝ) (room : q ≤ 2^h)
    (hw : Cslib.WordRAM.logWidth 8 (batchSize (samples q a)) ≤ w) :
    ∃ j, ExecutesSlice (M := real) w (Tournament.batch.program 17)
      (.initList (.inl 0) (Dense.tableEnc.encode (samples q a)))
      (vectorEnc.encode (List.ofFn (batch q h (List.finRange m) a).1)) j ∧
      j ≤ 16 + 25*m + 59*(m*q*(h+1)) := by
  obtain ⟨j,run,le⟩ := Tournament.batch_spec.executesSlice (batch_start (samples q a) hw)
    ((show Tournament.batch.size < 2^8 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) (space_of_width hw).1))
  rw [batch_eq a room] at run
  refine ⟨_,run,le.trans ?_⟩
  change medianTime m q + 1 ≤ _
  rw [medianTime,sort_bound]
  have bound : Nat.log 2 q ≤ h := (Nat.log_mono_right room).trans_eq (Nat.log_pow (by decide) h)
  have price := Nat.mul_le_mul_left (m*q) bound
  ring_nf at price ⊢
  omega

theorem medians_time (d c : ℕ) (a : Fin m → ℕ → ℝ)
    (hw : Cslib.WordRAM.logWidth 8 (batchSize (samples (72 * precision n d c) a)) ≤ w) :
    ∃ j, ExecutesSlice (M := real) w (Tournament.batch.program 17)
      (.initList (.inl 0) (Dense.tableEnc.encode (samples (72 * precision n d c) a)))
      (vectorEnc.encode (List.ofFn (medians n d c (List.finRange m) a).1)) j ∧
      j ≤ 16 + 25*m + 59*medianCost n m d c :=
  batch_time a (probe_room n d c) hw

open RealCut Observed CutCertificate

theorem estimate_time {V : Type} [DecidableEq V] {vs : List V} {src dst : Fin m → V}
    {G : Graph vs (List.finRange m) src dst} (s : Plan G)
    (d c : ℕ) (τ : ℝ) (z : Draw V)
    (hw : Cslib.WordRAM.logWidth 8
      (batchSize (samples (72 * precision vs.length d c) (Tape.sample s (MatchTurn.experiment V vs.length d c τ) z))) ≤ w) :
    ∃ j, ExecutesSlice (M := real) w (Tournament.batch.program 17)
      (.initList (.inl 0)
        (Dense.tableEnc.encode (samples (72 * precision vs.length d c) (Tape.sample s (MatchTurn.experiment V vs.length d c τ) z))))
      (vectorEnc.encode (List.ofFn (Tape.estimate s (MatchTurn.experiment V vs.length d c τ) z))) j ∧
      j ≤ 16 + 25*m + 59*medianCost vs.length m d c := by
  rw [← MatchTurn.matched_medians s d c τ z]
  exact medians_time d c _ hw

example : medianTime 0 0 + 1 = 16 := by decide

example (a b : ℝ) (le : a ≤ b) : middle [a,a,b,b] = b := by
  have h : Monotone (![a,a,b,b] ∘ Equiv.refl (Fin 4)) := by
    intro i j ij
    fin_cases i <;> fin_cases j <;> simp_all
  simpa [List.ofFn_succ] using sorted_middle (by decide) h

end
end UniformCut.Metered
