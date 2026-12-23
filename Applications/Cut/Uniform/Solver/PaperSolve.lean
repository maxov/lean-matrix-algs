import Applications.Cut.Uniform.Solver.NearLinearWork

/-! Use the precision schedule of the cut algorithm with the measured
sampled solver. Each statement concerns one fixed shifted system.
All eligible right-hand sides share the probability guarantee. -/
namespace UniformCut.RAM
noncomputable section
open MatrixAlgorithms GraphAlgorithms GraphAlgorithms.Elim Conditioning
variable {n m k p : ℕ} (G : GraphAlgorithms.Graph n m) {d : Vec n}

def rateTarget (n m : ℕ) : ℝ :=
  (8 * (m:ℝ))⁻¹ / (2 * RealCut.iters (List.finRange n))

theorem precision_bounds_with_slack (hn : 2 ≤ n) (hm : 0 < m) (density : m ≤ n^2)
    (room : Work.bits n ≤ p) (j : ℕ) :
    2 * accuracy p j ≤ SDD.tolerance (List.finRange m) 1 (8*m) (aMax n m) 1 (rateTarget n m) ∧
    accuracy p j ≤ SDD.tolerance (List.finRange m) 1 1 (wMax n m) (2^(p*j)) (absolute p) := by
  have cnt (a : ℕ) : Sides.count ℝ (List.finRange a) = a := by
    simp [Sides.count,RealCut.count_list]
  have h := Conditioning.bit_bounds_with_slack (vs := List.finRange n) (es := List.finRange m)
    (p := p) (b := j) (B := (2:ℝ)^(p*j)) (by simpa using hn)
    (by rw [cnt]; positivity) (by rw [cnt,cnt]; exact_mod_cast density)
    (by simpa using room) (by positivity) le_rfl
  simpa only [cnt,inv_inv,rateTarget] using h.2.2.2.2

theorem precision_bounds (hn : 2 ≤ n) (hm : 0 < m) (density : m ≤ n^2)
    (room : Work.bits n ≤ p) (j : ℕ) :
    accuracy p j ≤ SDD.tolerance (List.finRange m) 1 (8*m) (aMax n m) 1 (rateTarget n m) ∧
    accuracy p j ≤ SDD.tolerance (List.finRange m) 1 1 (wMax n m) (2^(p*j)) (absolute p) := by
  have h := precision_bounds_with_slack hn hm density room j
  have pos : 0 < accuracy p j := by unfold accuracy; positivity
  exact ⟨le_trans (by linarith only [pos] : accuracy p j ≤ 2 * accuracy p j) h.1,h.2⟩

theorem rate_trial (B : Incidence.Bins) (edges : ∀ i, G.src i ≠ G.dst i)
    (hn : 2 ≤ n) (hm : 0 < m) (density : m ≤ n^2) (room : Work.bits n ≤ p)
    (box : SDD.Bounds d G.weight 1 (8*m) (aMax n m)) (hk : 0 < k) (j : ℕ) :
    Incidence.trial B G d box.pos (logCopies_pos n k) (fun w =>
      failureIndicator (Checked G d (solverBits p j) (logCopies n k)
        (solveLimit n m (logCopies n k) k (solverBits p j)) 1 (rateTarget n m) w)) ≤
          2 / (k:ℝ) := by
  refine (Incidence.failure_mono B G d box.pos (logCopies_pos n k) ?_).trans
    (checked_near_trial G B box edges hk)
  intro w ok
  exact ok _ _ _ zero_le_one (by unfold rateTarget; positivity)
    (precision_bounds hn hm density room j).1

theorem walk_trial (B : Incidence.Bins) (edges : ∀ i, G.src i ≠ G.dst i)
    (hn : 2 ≤ n) (hm : 0 < m) (density : m ≤ n^2) (room : Work.bits n ≤ p)
    (box : SDD.Bounds (1 : Vec n) G.weight 1 1 (wMax n m)) (hk : 0 < k) (j : ℕ) :
    Incidence.trial B G 1 box.pos (logCopies_pos n k) (fun w =>
      failureIndicator (Checked G 1 (solverBits p j) (logCopies n k)
        (solveLimit n m (logCopies n k) k (solverBits p j)) (2^(p*j)) (absolute p) w)) ≤
          2 / (k:ℝ) := by
  refine (Incidence.failure_mono B G 1 box.pos (logCopies_pos n k) ?_).trans
    (checked_near_trial G B box edges hk)
  intro w ok
  exact ok _ _ _ (by positivity) (by unfold absolute; positivity)
    (precision_bounds hn hm density room j).2

end
end UniformCut.RAM
