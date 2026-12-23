import Applications.Cut.Uniform.Solver.Clocked
import Algorithms.Laplacian.Elimination.Theory.Incidence.Sampler
import Applications.Cut.Uniform.Solver.PaperSolve
import Applications.Cut.Uniform.Trials.Theory.Retries

/-! A fresh ticket law at each reached shifted system. The controller
may choose the next system using the complete preceding supplies.
A single high-confidence attempt suffices because replication and the
deadline depend logarithmically on the inverse failure probability. -/
noncomputable section
namespace UniformCut.RAM.Adaptive
open MatrixAlgorithms GraphAlgorithms GraphAlgorithms.Elim Conditioning

inductive Request (n m : ℕ) where
  | idle
  | rate (G : GraphAlgorithms.Graph n m) (d : Vec n) (edges : ∀ i, G.src i ≠ G.dst i)
      (box : SDD.Bounds d G.weight 1 (8*m) (aMax n m))
  | walk (G : GraphAlgorithms.Graph n m) (edges : ∀ i, G.src i ≠ G.dst i)
      (box : SDD.Bounds (1 : Vec n) G.weight 1 1 (wMax n m))

abbrev Tickets (n m k : ℕ) := Incidence.Supply (n+1) ((m+n)*logCopies n k)

variable {n m k p : ℕ}

def law (B : Incidence.Sampler) (k : ℕ) : Request n m → SC.DrawLaw (Tickets n m k)
  | .idle => .fixed Incidence.blank
  | .rate G d _ box => B.law G d box.pos k
  | .walk G _ box => B.law G 1 box.pos k

def success (p j k : ℕ) : Request n m → Tickets n m k → Prop
  | .idle, _ => True
  | .rate G d _ box, w => Incidence.Sampler.Fast G d box.pos k w ∧
      Timed G d (solverBits p j) (logCopies n k)
      (solveLimit n m (logCopies n k) k (solverBits p j)) 1 (rateTarget n m) w
  | .walk G _ box, w => Incidence.Sampler.Fast G 1 box.pos k w ∧
      Timed G 1 (solverBits p j) (logCopies n k)
      (solveLimit n m (logCopies n k) k (solverBits p j)) (2^(p*j)) (absolute p) w

theorem one (B : Incidence.Sampler) (hn : 2 ≤ n) (hm : 0 < m) (density : m ≤ n^2)
    (room : Work.bits n ≤ p) (hk : 0 < k) (j : ℕ) (a : Request n m) :
    (law B k a).mean (fun w => SC.miss (success p j k a w)) ≤ 4 / (k:ℝ) := by
  cases a with
  | idle => simp [law,SC.DrawLaw.fixed,success,SC.miss]; positivity
  | rate G d edges box =>
    apply B.fast G d box.pos hk
    intro w fast
    refine ⟨fast,?_⟩
    have good := fast.1
    have le := fast.2.1
    exact (checked_of_solves G box edges zero_le_one (by unfold rateTarget; positivity)
      (precision_bounds hn hm density room j).1
      (solves_of_accurate G box _ _ _ w good (bill_le G box.pos _ _ w le))).timed
  | walk G edges box =>
    apply B.fast G 1 box.pos hk
    intro w fast
    refine ⟨fast,?_⟩
    have good := fast.1
    have le := fast.2.1
    exact (checked_of_solves G box edges (by positivity) (by unfold absolute; positivity)
      (precision_bounds hn hm density room j).2
      (solves_of_accurate G box _ _ _ w good (bill_le G box.pos _ _ w le))).timed

def confidence (n d c : ℕ) := 4 * Retry.slots n d c * n^c

theorem confidence_bits (n d c : ℕ) :
    Nat.clog 2 (confidence n d c) ≤ Retry.attempts n d c + 2 := by
  apply Nat.clog_le_of_le_pow
  rw [confidence,mul_assoc,add_comm,pow_add]
  exact Nat.mul_le_mul (by decide : 4 ≤ 2^2) (Retry.room ..)

theorem confidence_pos (hn : 2 ≤ n) (d c : ℕ) : 0 < confidence n d c := by
  have np : 0 < n := by omega
  have := Work.bits_pos n
  unfold confidence Retry.slots
  positivity

theorem confidence_bound (hn : 2 ≤ n) (d c : ℕ) :
    Retry.slots n d c * (4 / (confidence n d c : ℝ)) ≤ ((n:ℝ)^c)⁻¹ := by
  have np : 0 < n := by omega
  have kp := confidence_pos hn d c
  rw [← mul_div_assoc,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  unfold confidence
  push_cast
  exact le_of_eq (by ring)

variable {S : Type}

/-- All calls meet their residual, accuracy and instruction bounds at
once. No independence between adaptive requests is required. -/
theorem solves (B : Incidence.Sampler) (hn : 2 ≤ n) (hm : 0 < m) (density : m ≤ n^2)
    (room : Work.bits n ≤ p) (d c j : ℕ) (request : S → Request n m)
    (step : S → Tickets n m (confidence n d c) → S) (start : S) :
    let k := confidence n d c
    let Q := Retry.slots n d c
    let tape := SC.DrawLaw.tape (fun s => law B k (request s)) step Q start
    tape.mean (fun t => SC.miss (SC.During step (fun s => success p j k (request s)) Q start t))
      ≤ ((n:ℝ)^c)⁻¹ := by
  intro k Q tape
  have kp := confidence_pos hn d c
  have prob := SC.DrawLaw.during (fun s => law B k (request s)) step
    (I := fun _ => True) (check := fun s => success p j k (request s))
    (ε := 4/(k:ℝ)) (by positivity)
    (fun s _ => by simpa only [and_true] using one B hn hm density room kp j (request s))
    Q (s := start) trivial
  exact prob.trans (confidence_bound hn d c)

/-- A deterministic reservation including the residual check in every
slot, even for a controller that uses the full quota. -/
theorem reservation (n m d c p j : ℕ) :
    let k := confidence n d c
    let Q := Retry.slots n d c
    let h := 1 + Nat.clog 2 (m+n) + (Retry.attempts n d c+2)
    Q * checkedLimit n m k (solverBits p j) ≤
      Q * (16000000 * ((m+n+1) * h^3 * (h+solverBits p j))) := by
  intro k Q h
  have le : levels (m+n) k ≤ h := Nat.add_le_add_left (confidence_bits ..) _
  apply Nat.mul_le_mul_left
  apply (checkedLimit_le ..).trans
  unfold nearWork
  dsimp only
  gcongr

end UniformCut.RAM.Adaptive
