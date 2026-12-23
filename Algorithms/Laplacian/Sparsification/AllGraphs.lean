import Algorithms.Laplacian.Sparsification.Unconditional

/-! The linear passes over the original and sampled graph are charged to
the corresponding input and output terms in the connected work bound. -/
noncomputable section
namespace GraphAlgorithms.Graph.Sparsification.Machine.General
open MatrixAlgorithms RAMLib RAMLib.Online RAMLib.Online.Flat
open Cslib.GenericRAM.Algebraic GraphAlgorithms.Elim GraphAlgorithms.Elim.Accelerated
open Resistance Augmentation
variable {n m k K Y w r q : ℕ} {G : Graph n m} {ε W : ℝ}
open RAMLib.Parameters (width time)
variable (d : Dimensions)

def overhead (W : ℝ) :=
  workload (d.n+1) (d.m+d.n) d.K (2*d.Y) W

private theorem passes (W : ℝ) :
    extendTime d.n d.m + 31*(expanded d).requested + 36 ≤ 2000*overhead d W := by
  let a := expanded d
  let l := levels (a.m+a.n) a.K
  have pos : 1 ≤ l := levels_pos ..
  have edges : a.m+a.n+1 ≤ (a.m+a.n+1)*l^5 := Nat.le_mul_of_pos_right _ (Nat.pow_pos pos)
  have samples : a.requested ≤ 48*(a.n*l*a.Y^2*(l+Nat.clog 2 a.Y)) := by
    apply le_trans (sample_count a.n a.m a.K a.Y)
    calc
      _ = 48 * (a.n*l*a.Y^2) := by unfold l; ring
      _ ≤ _ := Nat.mul_le_mul_left 48 (Nat.le_mul_of_pos_right _ (by omega))
  have eq : a.m = d.m + d.n := rfl
  change extendTime d.n d.m + 31*a.requested + 36 ≤ 2000 * workload a.n a.m a.K a.Y W
  unfold workload extendTime
  dsimp only
  unfold l at *
  omega

theorem total_fuel (W : ℝ) :
    fuel d W + 25 ≤ 165000002000 * overhead d W := by
  have inner : (expanded d).fuel W + 25 ≤ 165000000000 * overhead d W :=
    fuel_bound (expanded d) W
  have bound := passes d W
  unfold fuel
  split <;> omega

theorem clock_bound (i literals : ℕ) (W : ℝ) :
    Request.Driver.cachedTime d i literals (fuel d W) 15 + 9 ≤
      literals * time d.size i + 165000002000 * overhead d W := by
  have bound := total_fuel d W
  unfold Request.Driver.cachedTime Dimensions.size
  omega

/-- Spectral sparsification from the graph and two positive words.
The same guarantee covers isolated vertices, an empty edge set, loops,
zero weights and parallel edges. The total clock includes all random
draws and both linear passes over the graph. -/
theorem near_linear : ∃ (r : ℕ) (code : Flat.Program r) (D i literals : ℕ),
    ∀ {n m K Y : ℕ} (G : Graph n m) (ε : ℝ), 0 < K → 0 < ε → ε ≤ 1 → 1/ε ≤ Y →
      let d : Dimensions := ⟨n,m,K,Y⟩
      let W := scale G Y
      ∃ T, Correct code (Parameters.width (expanded d).size D) T G K Y ε ∧
        Budget code (Parameters.width (expanded d).size D) (request G K Y) (bits d) ∧
        T+9 ≤ literals * time d.size i + 165000002000 * overhead d W ∧
        outputCount d = min m (192*levels (m+n) K*n*Y^2) := by
  obtain ⟨r,code,D,i,literals,ok⟩ := verified
  refine ⟨r,code,D,i,literals,?_⟩
  intro n m K Y G ε hk he small inv
  obtain ⟨good,budget⟩ := ok G ε hk he small inv
  refine ⟨_,good,budget,clock_bound ⟨n,m,K,Y⟩ i literals _,?_⟩
  apply congrArg (min m)
  change draws (n+1) (m+n) K (2*Y) = _
  simp only [draws,Nat.add_sub_cancel]
  ring

end GraphAlgorithms.Graph.Sparsification.Machine.General
