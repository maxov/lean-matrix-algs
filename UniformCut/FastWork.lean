import UniformCut.TestWork

/-! The fast branch consumes a table of measured probes. Its return value
is the weight vector retained by MatchTurn.move. -/
namespace UniformCut.SparseTests.RAM
open MatrixAlgorithms MatrixAlgorithms.Kernel Matrix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {n m z w o : ℕ} {s t : D}

open Work CutCertificate
variable {q : ℕ} (xs : List ((Fin m ⊕ Fin q) × Fin m)) (u : Vec m)

theorem scores_eq (y : Vec m) :
    (stream xs u).tests.matrix *ᵥ y = pack (scores xs (capacities xs u).1 u y).1 := by
  funext i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  rw [COO.mul_apply,pack,Function.comp_apply,Equiv.symm_apply_apply,
    scores,scatter_spec,total_get]
  apply Finset.sum_congr rfl
  intro k _
  rw [coeff_eq]
  simp [Stream.tests,stream]

variable (K : ℝ) (x : Fin m ⊕ Fin q → ℝ) (samples : Fin m → ℕ → ℝ) (n d c : ℕ)

def measured : Batch where
  toRequest := ⟨m+q,m,xs.length,stream xs u,pack x⟩
  K := K
  q := 72 * precision n d c
  pos := Nat.mul_pos (by decide) ((bits_pos _).trans_le (precision_ge ..))
  table := (Metered.samples (72 * precision n d c) samples).A

theorem next_eq :
    (measured xs u K x samples n d c).next =
      List.ofFn (pack (Metered.fast n d c (List.finRange m) xs
        (capacities xs u).1 u K x samples).1.2) := by
  dsimp only [Batch.next,measured,Stream.next]
  rw [Metered.batch_eq samples (probe_room n d c),scores_eq]
  rfl

theorem measured_time
    (hw : Cslib.WordRAM.logWidth 9 (measured xs u K x samples n d c).size ≤ w)
    (fit : InputFits w (batchEnc.encode (measured xs u K x samples n d c))) :
    ∃ j, ExecutesSlice (M := real) w (fast.program 21)
      (.initList (.inl 0) (batchEnc.encode (measured xs u K x samples n d c)))
      (vectorEnc.encode (List.ofFn (pack (Metered.fast n d c (List.finRange m) xs
        (capacities xs u).1 u K x samples).1.2))) j ∧
      j ≤ 27*(m+q)+49*m+62*xs.length+59*medianCost n m d c+131 := by
  have wide : 9 ≤ w := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hw
  obtain ⟨j,run,le⟩ := fast_time.executesSlice (fast_start _ hw fit)
    ((by decide : fast.size < 2^9).trans_le (Nat.pow_le_pow_right (by decide) wide))
  rw [next_eq] at run
  refine ⟨_,run,le.trans ?_⟩
  rw [fast_bound]
  dsimp only [measured,medianCost]
  have bound := (Nat.log_mono_right (b := 2) (probe_room n d c)).trans_eq
    (Nat.log_pow (by decide) (probeDepth n d c))
  have price := Nat.mul_le_mul_left (m*(72*precision n d c)) bound
  ring_nf at price ⊢
  omega

example : (measured ([] : List ((Fin 0 ⊕ Fin 1) × Fin 0))
    Fin.elim0 0 (fun _ => 7) Fin.elim0 n d c).next = [7] := by
  rw [next_eq]
  simp [List.ofFn_succ,pack,Metered.fast,Weights.step]


end
end UniformCut.SparseTests.RAM
