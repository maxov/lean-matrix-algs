import Algorithms.Laplacian.Variants.Tickets.Radix.Connected
import Algorithms.Laplacian.Variants.Tickets.Laplacian.Cholesky
import Algorithms.Laplacian.Variants.Tickets.Laplacian.Solve
import Mathlib.Tactic.FinCases

/-! Singular path with a split edge. The first vertex has no edge to the
last, so pinning the last vertex would leave a zero shift at the first. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Laplacian.Checks
open MatrixAlgorithms MatrixAlgorithms.SparseFactor Matrix Cslib.GenericRAM
noncomputable section

def chain : Graph 3 3 :=
  ⟨![0,0,1],![1,1,2],![1/3,2/3,1],fun i => by fin_cases i <;> norm_num⟩

theorem solution : chain.lap *ᵥ ![2,1,0] = ![1,0,-1] := by
  rw [Graph.lap_apply,Graph.transpose_apply]
  ext i
  fin_cases i <;> norm_num (config := {decide := true})
    [chain,Graph.gather,Graph.flux,Fin.sum_univ_three]

theorem chain_run (B : Bins) {w : ℕ}
    (hw : Cslib.WordRAM.logWidth 12 (scale 3 3 (logCopies 3 8) 3) ≤ w) :
    ∃ (y : LapTape 3 3 (logCopies 3 8) → Vec 3) (j : LapTape 3 3 (logCopies 3 8) → ℕ),
      (∀ t, Returns chain ![1,0,-1] 3 t w (j t) (y t)) ∧
      lapTrial B chain (logCopies_pos 3 8) (fun t => failureIndicator
        (chain.energy (y t - ![2,1,0]) ≤ 1/32 ∧ j t ≤ 16000000 * nearWork 3 3 8 3)) ≤ 1/4 := by
  obtain ⟨y,j,run,_,tail⟩ := near_linear chain ![1,0,-1] 3 B (by decide : 0 < 8) hw
  refine ⟨y,j,run,le_trans (average_mono B _ _ ?_) (tail.trans (by norm_num))⟩
  intro t
  unfold failureIndicator
  split_ifs with h ok ok
  · exact le_rfl
  · exact zero_le_one
  · exfalso
    apply h
    refine ⟨?_,ok.2⟩
    have le := ok.1 _ solution
    have sq := pow_le_pow_left₀ (Real.sqrt_nonneg _) le 2
    have cost : chain.energy ![2,1,0] = 2 := by
      rw [Graph.energy,solution]
      norm_num [dotProduct,Fin.sum_univ_three]
    rw [mul_pow,Graph.seminorm_sq,Real.sq_sqrt (chain.energy_nonneg _),cost] at sq
    exact sq.trans_eq (by norm_num)
  exact le_rfl

/-- A quarter-error factor uses four times the half-error copy count. -/
theorem quarter_factor (B : Bins) {w : ℕ}
    (hw : Cslib.WordRAM.logWidth 12 (volume 3 3 (4 * logCopies 3 8)) ≤ w) :
    ∃ (f : LapTape 3 3 (4 * logCopies 3 8) → Raw 3 3)
      (j : LapTape 3 3 (4 * logCopies 3 8) → ℕ),
      (∀ t, Built chain t w (j t) (f t)) ∧
      lapTrial B chain (Nat.mul_pos (by decide : 0 < 4) (logCopies_pos 3 8))
        (fun t => failureIndicator (Approximates chain (1/4) (f t))) ≤ 1/8 := by
  have copies : 16 * (4 * (levels 3 8 : ℝ) / (1/4))^2 ≤ ((4 * logCopies 3 8 : ℕ) : ℝ) := by
    unfold logCopies
    push_cast
    exact le_of_eq (by ring)
  obtain ⟨f,j,run,tail,_⟩ := factor_trial chain (Nat.mul_pos (by decide) (logCopies_pos 3 8))
    B (by norm_num : (0:ℝ) < 1/4) (by norm_num) (by decide : 0 < 8) copies hw
  exact ⟨f,j,run,by norm_num at tail; exact tail⟩

/-- The factor must have zero energy on constants. A strictly positive
regularizer left in the output would invalidate this test. -/
theorem null_direction (B : Bins) {w : ℕ}
    (hw : Cslib.WordRAM.logWidth 12 (volume 3 3 (logCopies 3 8)) ≤ w) :
    ∃ (f : LapTape 3 3 (logCopies 3 8) → Raw 3 3)
      (L : LapTape 3 3 (logCopies 3 8) → Schur.Mat 3)
      (j : LapTape 3 3 (logCopies 3 8) → ℕ),
      (∀ t, Built chain t w (j t) (f t) ∧ Encodes (f t) (L t)) ∧
      lapTrial B chain (logCopies_pos 3 8) (fun t =>
        failureIndicator (quad (ldlt (f t) (L t)) (fun _ => 1) = 0)) ≤ 1/8 := by
  obtain ⟨f,L,j,run,tail,_⟩ := cholesky_trial chain (logCopies_pos 3 8) B
    (by norm_num : (0:ℝ) < 1/2) le_rfl (by decide) (half_copies 3 8) hw
  refine ⟨f,L,j,run,(average_mono B _ _ ?_).trans (tail.trans (by norm_num))⟩
  intro t
  unfold failureIndicator
  split_ifs with h ok ok
  · exact le_rfl
  · exact zero_le_one
  · have bounds := ok (fun _ => 1)
    simp only [Graph.energy_eq,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,
      Finset.sum_const_zero] at bounds
    exact (h (le_antisymm bounds.2 bounds.1)).elim
  exact le_rfl

theorem chain_cubic (B : Bins) {w : ℕ}
    (hw : Cslib.WordRAM.logWidth 12 (volume 3 3 (copiesFor 3 8 (1/2))) ≤ w) :
    let r := copiesFor 3 8 (1/2)
    ∃ (f : LapTape 3 3 r → Raw 3 3) (j : LapTape 3 3 r → ℕ),
      (∀ t, Radix.Built chain t w (j t) (f t)) ∧
      lapTrial B chain (copiesFor_pos 3 8 (by norm_num : (0:ℝ) < 1/2))
        (fun t => (j t : ℝ)) ≤ 1600 * ((Radix.coefficient 2 (1/2) * 3 * (1+Nat.clog 2 3)^3 : ℕ) : ℝ) := by
  have cover : ∀ i, ∃ j, chain.src j = i ∨ chain.dst j = i := by
    intro i
    fin_cases i
    · exact ⟨0,.inl rfl⟩
    · exact ⟨0,.inr rfl⟩
    exact ⟨2,.inr rfl⟩
  obtain ⟨f,L,j,run,_,_,mean⟩ := Radix.cubic_cholesky chain B
    (by norm_num : (0:ℝ) < 1/2) le_rfl (by decide : 0 < 8)
    (by decide : 8 ≤ 3^2) (by decide) cover hw
  exact ⟨f,j,fun t => (run t).1,mean⟩

/-- At an exact bucket boundary the fractional part changes the integer
quotient. Dropping the correction in the radix reader would return zero. -/
theorem boundary :
    let u : Ticket := ⟨1/3,by norm_num,by norm_num⟩
    digit 5 u * 3 / 5 = 0 ∧ bucket u 3 = 1 := by
  let u : Ticket := ⟨1/3,by norm_num,by norm_num⟩
  have d : digit 5 u = 1 := (Nat.floor_eq_iff (by norm_num [u])).mpr (by norm_num [u])
  change digit 5 u * 3 / 5 = 0 ∧ bucket u 3 = 1
  rw [bucket_step 5 u (by decide) (by decide),d]
  norm_num [u]

theorem connected : chain.PositiveConnected := by
  let R := fun x y => ∃ e, chain.src e = x ∧ chain.dst e = y ∧ 0 < chain.weight e
  have l : Relation.EqvGen R 0 1 := .rel _ _ ⟨0,rfl,rfl,by norm_num [chain]⟩
  have r : Relation.EqvGen R 1 2 := .rel _ _ ⟨2,rfl,rfl,by norm_num [chain]⟩
  have middle (i : Fin 3) : Relation.EqvGen R i 1 := by
    fin_cases i
    · exact l
    · exact .refl _
    exact .symm _ _ r
  exact fun i j => .trans _ _ _ (middle i) (.symm _ _ (middle j))

theorem centered : chain.lap *ᵥ ![1,0,-1] = ![1,0,-1] := by
  rw [Graph.lap_apply,Graph.transpose_apply]
  ext i
  fin_cases i <;> norm_num (config := {decide := true})
    [chain,Graph.gather,Graph.flux,Fin.sum_univ_three]

theorem chain_fast (B : Bins) {w : ℕ}
    (hw : Cslib.WordRAM.logWidth 12 (scale 3 3 (logCopies 3 12) (precision (1/10))) ≤ w) :
    ∃ (y : LapTape 3 3 (logCopies 3 12) → Vec 3) (j : LapTape 3 3 (logCopies 3 12) → ℕ),
      (∀ t, Radix.Returns chain ![1,0,-1] (precision (1/10)) t w (j t) (y t)) ∧
      lapTrial B chain (logCopies_pos 3 12) (fun t => failureIndicator
        (chain.seminorm (y t - ![1,0,-1]) ≤ (1/10) * chain.seminorm ![1,0,-1])) ≤ 1/4 := by
  have sum : ∑ i : Fin 3, (![1,0,-1] : Vec 3) i = 0 := by norm_num [Fin.sum_univ_three]
  obtain ⟨x,y,j,sol,zero,run,_,tail⟩ := Radix.paper_solve chain B connected (by decide)
    ![1,0,-1] sum (by norm_num : (0:ℝ) < 1/10) (by decide : 0 < 12) (by decide : 12 ≤ 3^3) hw
  have eq : x = ![1,0,-1] := (connected.centered (by decide) sum).unique
    ⟨sol,zero⟩ ⟨centered,sum⟩
  subst x
  refine ⟨y,j,run,(average_mono B _ _ ?_).trans (tail.trans (by norm_num))⟩
  intro t
  unfold failureIndicator
  split_ifs <;> first | norm_num1; done | grind

end
end GraphAlgorithms.Elim.Incidence.Machine.Laplacian.Checks
