import Algorithms.Laplacian.Elimination.Theory.Parameters
import Algorithms.Laplacian.Variants.Tickets.Laplacian.Factor
import Algorithms.Laplacian.Variants.Shifted.NearLinear

/-! Solve the original singular system. The solver uses the entire vertex
pool, so it needs neither component labels nor a grounding map. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Laplacian
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.SparseFactor
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section
variable {n m r k w : ℕ} (G : Graph n m) (b : Vec n) (p : ℕ)
    (hr : 0 < r) (u : LapTape n m r)

theorem answer_relative {F : Raw n n} (ok : Approximates G (1/2) F) :
    G.Relative b (Refinement.answer (problem G b p) F) ((2:ℝ)^p)⁻¹ := by
  let a := problem G b p
  let v : ℕ → Vec n := Preconditioned.iterate Edges.shiftedLap family (Refinement.task a F)
  refine G.relative_of_compatible (compatible G ok) v rfl ?_ p
  intro i
  change richardson (system G 0).mulVecLin (action F.ops F.pivot) b 0 1 (i+1) =
    v i - MatrixAlgorithms.SparseFactor.run (transposed F.ops)
      (divide F.pivot (MatrixAlgorithms.SparseFactor.run F.ops (G.lap *ᵥ v i - b)))
  rw [richardson,Function.iterate_succ_apply',one_smul]
  change v i + action F.ops F.pivot (b - system G 0 *ᵥ v i) = _
  rw [show system G 0 = G.lap by simp [system],← neg_sub (G.lap *ᵥ v i),map_neg,← sub_eq_add_neg]
  rfl

def program : Block := .seq prepare solve

def Returns (u : LapTape n m r) (w j : ℕ) (y : Vec n) : Prop :=
  ExecutesSlice (M := real) w (program.program 17)
    (.initList (.inl 0) (input G b p u)) (vectorEnc.encode (List.ofFn y)) j

def limit (n m r p q : ℕ) := setupLimit n m r q + Refinement.cost n m q p

theorem limit_mono {a b : ℕ} (h : a ≤ b) (n m r p : ℕ) :
    limit n m r p a ≤ limit n m r p b := by
  unfold limit setupLimit
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _) _) _) (cost_mono h ..)

/-- Every tape halts. Spectral accuracy is needed only for the error clause. -/
theorem execute (hw : Cslib.WordRAM.logWidth 12 (scale n m r p) ≤ w) :
    ∃ y j, Returns G b p u w j y ∧ j ≤ limit n m r p (lapOutcome G hr u).draws ∧
      (Spectral G (1/2) (lapOutcome G hr u) → G.Relative b y ((2:ℝ)^p)⁻¹) := by
  obtain ⟨wide,fit,bits⟩ := fits_scale (problem G b p) r hw
  obtain ⟨s,init,src⟩ := prepare_spec G b p u wide fit
  obtain ⟨t,F,run,rep,out,_⟩ := solve_nonneg_spec (fun _ => le_rfl) hr src bits
  obtain ⟨j,le,exec⟩ := init.within.seq run
  have pc : program.size < 2^12 := by decide
  refine ⟨_,j+1,out.halt exec (pc.trans_le (Nat.pow_le_pow_right (by decide)
    ((Nat.le_mul_of_pos_right 12 (Nat.succ_pos _)).trans hw))),?_,
    fun h => answer_relative G b p (factor_approx G rep h)⟩
  change j ≤ prepTime n + charge n m r p (lapOutcome G hr u) at le
  unfold limit setupLimit
  unfold charge at le
  have := path_budget G hr u
  omega

private theorem expected_limit (B : Bins) (steps : LapTape n m r → ℕ)
    (le : ∀ u, steps u ≤ limit n m r p (lapOutcome G hr u).draws) :
    lapTrial B G hr (fun u => (steps u : ℝ)) ≤ limit n m r p (meanDraws n m r) := by
  let a := limit n m r p 0
  let slope := rate ((m+n)*r)+109+4*p*34
  have linear (q : ℕ) : limit n m r p q = a + slope*q := by
    unfold a slope limit setupLimit Refinement.cost Refinement.stepCost
    ring
  rw [linear]
  refine (lap_mean B G hr (a := a) (b := slope) (Nat.cast_nonneg _) ?_).trans_eq ?_
  · intro t
    exact_mod_cast (le t).trans_eq (linear _)
  unfold meanDraws
  push_cast
  ring

/-- One tape supplies a joint guarantee for all consistent demands and
precisions. The bound counts the actual steps through halt. -/
theorem solve_trial (B : Bins) (hk : 0 < k) :
    lapTrial B G (logCopies_pos n k) (fun t => failureIndicator
      (∀ (b : Vec n) (p w : ℕ), Cslib.WordRAM.logWidth 12 (scale n m (logCopies n k) p) ≤ w →
        ∃ y j, Returns G b p t w j y ∧ G.Relative b y ((2:ℝ)^p)⁻¹ ∧
          j ≤ limit n m (logCopies n k) p (drawLimit n m (logCopies n k) k))) ≤ 2 / (k:ℝ) := by
  apply lap_joint B G _ (by norm_num : (0:ℝ) < 1/2) le_rfl hk (half_copies n k)
  intro t ok fast rhs bits width hw
  obtain ⟨y,j,run,le,acc⟩ := execute G rhs bits (logCopies_pos n k) t hw
  exact ⟨y,j,run,acc ok,le.trans (limit_mono fast ..)⟩

theorem expected_solve (B : Bins) (hw : Cslib.WordRAM.logWidth 12 (scale n m r p) ≤ w) :
    ∃ steps : LapTape n m r → ℕ,
      (∀ t, ∃ y, Returns G b p t w (steps t) y) ∧
      lapTrial B G hr (fun t => (steps t : ℝ)) ≤ limit n m r p (meanDraws n m r) := by
  choose y j run le _ using fun t => execute G b p hr t hw
  exact ⟨j,fun t => ⟨_,run t⟩,expected_limit G p hr B j le⟩

theorem limit_near (n m k p : ℕ) :
    limit n m (logCopies n k) p (drawLimit n m (logCopies n k) k) ≤
      16000000 * nearWork n m k p := by
  refine le_trans ?_ (workLimit_le n m k p)
  unfold limit setupLimit workLimit prepTime overhead Refinement.checkTime
  dsimp only
  omega

/-- The same actual executions witness the unconditional expectation and
the joint error/time guarantee. For consistent demand, the relative
seminorm bound holds against every representative of the solution. -/
theorem near_linear (B : Bins) (hk : 0 < k)
    (hw : Cslib.WordRAM.logWidth 12 (scale n m (logCopies n k) p) ≤ w) :
    ∃ (answer : LapTape n m (logCopies n k) → Vec n)
      (steps : LapTape n m (logCopies n k) → ℕ),
      (∀ t, Returns G b p t w (steps t) (answer t)) ∧
      lapTrial B G (logCopies_pos n k) (fun t => (steps t : ℝ)) ≤
        16000000 * (nearWork n m k p : ℝ) ∧
      lapTrial B G (logCopies_pos n k) (fun t => failureIndicator
        (G.Relative b (answer t) ((2:ℝ)^p)⁻¹ ∧ steps t ≤ 16000000 * nearWork n m k p)) ≤
          2 / (k:ℝ) := by
  choose y j run le acc using fun t => execute G b p (logCopies_pos n k) t hw
  have cap := limit_near n m k p
  refine ⟨y,j,run,(expected_limit G p _ B j le).trans ?_,?_⟩
  · have q : meanDraws n m (logCopies n k) ≤ drawLimit n m (logCopies n k) k := by
      unfold meanDraws drawLimit levels
      rw [mul_assoc 2]
      exact Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)
    exact_mod_cast (limit_mono q n m (logCopies n k) p).trans cap
  apply lap_joint B G _ (by norm_num : (0:ℝ) < 1/2) le_rfl hk (half_copies n k)
  intro t ok fast
  exact ⟨acc t ok,(le t).trans ((limit_mono fast ..).trans cap)⟩

/-- For a requested tolerance, the precision word suffices for every
exact solution. The input need only include b, even when x is nonunique. -/
theorem solve_epsilon (B : Bins) {ε : ℝ} (he : 0 < ε) (hk : 0 < k)
    (hw : Cslib.WordRAM.logWidth 12 (scale n m (logCopies n k) (precision ε)) ≤ w) :
    ∃ (answer : LapTape n m (logCopies n k) → Vec n)
      (steps : LapTape n m (logCopies n k) → ℕ),
      (∀ t, Returns G b (precision ε) t w (steps t) (answer t)) ∧
      lapTrial B G (logCopies_pos n k) (fun t => (steps t : ℝ)) ≤
        16000000 * (nearWork n m k (precision ε) : ℝ) ∧
      lapTrial B G (logCopies_pos n k) (fun t => failureIndicator
        (G.Relative b (answer t) ε ∧ steps t ≤ 16000000 * nearWork n m k (precision ε))) ≤
          2 / (k:ℝ) := by
  obtain ⟨y,j,run,mean,tail⟩ := near_linear G b (precision ε) B hk hw
  refine ⟨y,j,run,mean,(average_mono B _ _ ?_).trans tail⟩
  intro t
  unfold failureIndicator
  split_ifs with h ok ok
  · exact le_rfl
  · exact zero_le_one
  · exact (h ⟨fun x hx => (ok.1 x hx).trans
      (mul_le_mul_of_nonneg_right (precision_le he) (Real.sqrt_nonneg _)),ok.2⟩).elim
  exact le_rfl

end
end GraphAlgorithms.Elim.Incidence.Machine.Laplacian
