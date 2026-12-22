import Algorithms.Laplacian.Solve.Theory.Connected
import Algorithms.Laplacian.Variants.Tickets.Radix.Paper
import Algorithms.Laplacian.Variants.Tickets.Radix.Solve

/-! Connected, unshifted inputs. A zero-sum demand suffices. The error
is relative to the unique zero-mean representative, regardless of the
constant offset of the computed iterate. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Radix
open MatrixAlgorithms MatrixAlgorithms.SparseFactor GraphAlgorithms.Schur Matrix
open Laplacian (Encodes ldlt Sandwich)
noncomputable section
variable {n m r k w : ℕ} (G : Graph n m) {ε : ℝ}

/-- Simultaneous high-probability output size, accuracy and time for
the standalone builder. The two size bounds count different objects. -/
theorem factor_joint (B : Bins) (hr : 0 < r) (he : 0 < ε) (half : ε ≤ 1/2) (hk : 0 < k)
    (copies : 16 * (4 * (levels n k : ℝ) / ε)^2 ≤ r)
    (hw : Cslib.WordRAM.logWidth 12 (volume n m r) ≤ w) :
    let d := drawLimit n m r k
    lapTrial B G hr (fun u => failureIndicator
      (∃ F : Raw n n, ∃ L j, Built G u w j F ∧ Encodes F L ∧ Sandwich G ε (ldlt F L) ∧
        F.ops.length ≤ d ∧ nnz L ≤ n+d ∧ j ≤ allowance n m r + 295*d)) ≤ 3 / (k:ℝ) := by
  apply lap_fast B G hr he half hk copies
  intro t ok fast scan
  obtain ⟨F,j,run,rep,time⟩ := execute G hr t hw
  obtain ⟨L,enc,le⟩ := Laplacian.encoded G hr (lap_path G hr t) rep
  exact ⟨F,L,j,run,enc,Laplacian.matrix_bound G enc (Laplacian.factor_approx G rep ok),
    rep.length.trans fast,le.trans (Nat.add_le_add_left fast _),by omega⟩

/-- Theorem 1.2 in energy seminorm, including construction and halt.
The reference solution is quantified outside the random experiment. -/
theorem paper_solve (B : Bins) (connected : G.PositiveConnected) (hn : 1 < n)
    (b : Vec n) (sum : ∑ i, b i = 0) (he : 0 < ε) {a : ℕ}
    (hk : 0 < k) (poly : k ≤ n^a)
    (hw : Cslib.WordRAM.logWidth 12 (scale n m (logCopies n k) (precision ε)) ≤ w) :
    let p := precision ε
    let T : ℕ := 20000000 * (1+a)^3 * m * (1+Nat.clog 2 n)^3 * (1+p)
    ∃ (x : Vec n) (answer : LapTape n m (logCopies n k) → Vec n)
      (steps : LapTape n m (logCopies n k) → ℕ),
      G.lap *ᵥ x = b ∧ (∑ i, x i) = 0 ∧
      (∀ t, Returns G b p t w (steps t) (answer t)) ∧
      lapTrial B G (logCopies_pos n k) (fun t => (steps t : ℝ)) ≤ T ∧
      lapTrial B G (logCopies_pos n k) (fun t => failureIndicator
        (G.seminorm (answer t - x) ≤ ε * G.seminorm x ∧ steps t ≤ T)) ≤ 3 / (k:ℝ) := by
  obtain ⟨x,⟨sol,zero⟩,_⟩ := connected.centered (by omega) sum
  have cover := connected.covers hn
  have size := vertices_le G cover
  obtain ⟨y,j,run,mean,tail⟩ := solve_epsilon G b B he hk poly (by omega) cover hw
  refine ⟨x,y,j,sol,zero,run,mean,(average_mono B _ _ ?_).trans tail⟩
  intro t
  unfold failureIndicator
  split_ifs with h ok ok
  · exact le_rfl
  · exact zero_le_one
  · exact (h ⟨ok.1 x sol,ok.2⟩).elim
  exact le_rfl

end
end GraphAlgorithms.Elim.Incidence.Machine.Radix
