import Applications.Cut.Uniform.Reference.Online

/-! Instantiate the measured controller with the actual deadline of the
checked solver. Its ticket-law guarantee applies to any adaptive stream
of legal requests. Realizing the game's transitions with those requests
is a separate refinement obligation. -/
noncomputable section
namespace UniformCut.RAM
open GraphAlgorithms Work Sides Conditioning
open GraphAlgorithms.Elim (levels)
open RAMLib.Online.Flat (Exit)

def solveDeadline (n m : ℕ) :=
  checkedLimit n m (Adaptive.confidence n onlineExponent 5)
    (solverBits (precision n onlineExponent 5) 13)

variable {n m : ℕ}

theorem levels_bound (hn : 2 ≤ n) (density : m ≤ n^2) :
    levels (m+n) (Adaptive.confidence n onlineExponent 5) ≤ 4000 * bits n := by
  have h := bits_two hn
  have size : Nat.clog 2 (m+n) ≤ bits n * 3 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_mul]
    have : n ≤ n^2 := Nat.le_self_pow (by decide) _
    exact (show m+n ≤ n^3 by nlinarith).trans (Nat.pow_le_pow_left (width n).le _)
  have c := Adaptive.confidence_bits n onlineExponent 5
  have fixed : bits (400 * (3*onlineExponent+5+4)) = 20 := by decide
  rw [Retry.attempts,fixed] at c
  unfold levels onlineExponent at *
  omega

theorem solveDeadline_small (hn : 2 ≤ n) (density : m ≤ n^2) :
    solveDeadline n m ≤ (n+m)*bits n^94 := by
  have h := bits_two hn
  have size := levels_bound hn density
  have prec : solverBits (precision n onlineExponent 5) 13 ≤ 260000 * bits n := by
    unfold solverBits precision onlineExponent
    omega
  apply (checkedLimit_le ..).trans
  unfold nearWork
  dsimp only
  calc
    _ ≤ 16000000 * ((2*(n+m)) * (4000 * bits n)^3 * (4000 * bits n + 260000 * bits n)) := by
      gcongr
      omega
    _ = (n+m)*((16000000 * 2 * 4000^3 * 264000)*bits n^4) := by ring
    _ ≤ (n+m)*(bits n^90*bits n^4) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        ((by decide : 16000000 * 2 * 4000^3 * 264000 ≤ 2^90).trans (Nat.pow_le_pow_left h _)))
    _ ≤ _ := by
      rw [← pow_add]

theorem solveDeadline_le (hn : 2 ≤ n) (density : m ≤ n^2) :
    solveDeadline n m ≤ (n+m)*bits n^onlineExponent :=
  (solveDeadline_small hn density).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (bits_pos n) (by decide)))

theorem joint_budget (hn : 2 ≤ n) (H : Congestion.Network (Fin n) (Fin m)) :
    1/(2:ℝ)^H.autoBits + (((n:ℝ)^5)⁻¹ + 1 / 2^(bits n*5)) + ((n:ℝ)^5)⁻¹ ≤ ((n:ℝ)^3)⁻¹ := by
  have lo : (2:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ) < n := by linarith
  have size := H.normalized_input.size
  rw [Fintype.card_fin] at size
  have tape : (n:ℝ)^5 ≤ 2^(bits n*5) := by
    rw [pow_mul]
    exact_mod_cast Nat.pow_le_pow_left (width n).le 5
  calc
    _ ≤ 1/(4*(n:ℝ)^3) + (((n:ℝ)^5)⁻¹ + 1/n^5) + ((n:ℝ)^5)⁻¹ := by gcongr
    _ ≤ _ := by field_simp; nlinarith

/-- Original-graph approximation from the online hierarchy and the
finite-bit reference game. The solver failure allowance remains available
for a refinement that implements the game's numerical calls. -/
theorem priced (G : GraphAlgorithms.Graph n m) (hn : 2 ≤ n)
    (loopfree : ∀ e, G.src e ≠ G.dst e) (pos : ∀ e, 0 < G.weight e)
    (connected : ∀ S, Cut.Valid S → 0 < Cut.capacity G S) (density : m ≤ n^2) :
    ∃ (t : ℝ) (F : Side ℝ (List.finRange n)), (t,F.val.toFinset) = thresholdCut G hn ∧
      ∃ cert : Clipping.Certificate (List.finRange n) (List.finRange m) G.src G.dst G.weight t F,
      let H := Work.roundedNetwork G.src G.dst cert
      ∃ out : Exit 25 → ControllerOutput n,
        (∀ y, H.ApproxOutput y → FromRows G loopfree t F H y 5 (solveDeadline n m) (out y)) ∧
        H.approximatorRun.expectReal (fun a => a.result.elim 1
          (fun y => finiteRisk G F 5 (out y))) + ((n:ℝ)^5)⁻¹ ≤ ((n:ℝ)^3)⁻¹ := by
  obtain ⟨t,F,eq,cert,_,_,out,run,_,risk⟩ :=
    online G hn loopfree pos connected density 5 _ (solveDeadline_le hn density)
  exact ⟨t,F,eq,cert,out,run,(add_le_add_left risk _).trans
    (joint_budget hn (Work.roundedNetwork G.src G.dst cert))⟩

end UniformCut.RAM
