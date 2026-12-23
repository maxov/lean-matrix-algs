module

public import Algorithms.Solvers.BoxSimplex.Theory.Oracle

/-! A full predictor-corrector step. The relative Lipschitz estimate
permits unit steps at both stages. The predictor contributes to the
running average and the corrector pays for its regret. -/
@[expose] public section
noncomputable section
namespace RAMLib.BoxSimplex
open Entropy Finset

variable {X Y : Type} [Fintype X] [Fintype Y]
variable (A : X → Y → ℝ) (b : Y → ℝ) (c : X → ℝ) (E : ℝ → ℝ)

/-- A normalized exponential implementation need only control the
logarithm of each reweighting factor over this finite range. -/
def Precision (b : Y → ℝ) (E : ℝ → ℝ) (δ : ℝ) :=
  ∀ j r, |r| ≤ (|b j|+2)/16 → 0 < E r ∧ |Real.log (E r) - r| ≤ δ

structure State (X Y : Type) where
  z : Point X Y
  t : Y → ℝ

def State.Valid (s : State X Y) := BoxSimplex.Valid s.z ∧ Interior s.t

variable (s : State X Y)

def predictAt := forward A (gradient A b c s.z) s.z E 16 s.z.y

def step : State X Y :=
  let g := gradient A b c (predictAt A b c E s)
  ⟨forward A g s.z E 32 s.t,auxiliary A g s.z E 32 s.t⟩

def potential (u : Point X Y) := divergence A 32 s.z u + 32 * kl s.t u.y

variable {A b c E s} {δ : ℝ}

private theorem accurate (norm : Columns A) (pr : Precision b E δ) {z : Point X Y}
    (hz : Valid z) (c : X → ℝ) : Accurate E δ (gradient A b c z) := by
  intro j r h
  apply pr j
  apply h.trans
  simp only [gradient,Pi.neg_apply,abs_neg,score]
  have one : |∑ i, z.x i * A i j| ≤ 1 := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (norm j)
    exact sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hz.1 i)
  linarith [abs_add_le (b j) (∑ i, z.x i * A i j)]

theorem potential_nonneg (norm : Columns A) (hs : s.Valid) {u : Point X Y}
    (hu : Feasible u) : 0 ≤ potential A s u :=
  add_nonneg (norm.nonneg (by norm_num) hs.1 hu)
    (mul_nonneg (by norm_num) (kl_nonneg hs.2 hu.2))

theorem step_spec (norm : Columns A) (pr : Precision b E δ) (c : X → ℝ) (hs : s.Valid) :
    let p := predictAt A b c E s
    let w := step A b c E s
    Valid p ∧ w.Valid ∧ ∀ u, Feasible u →
      payoff A b c p.x u.y - payoff A b c u.x p.y ≤
        potential A s u - potential A w u + 160*δ := by
  intro p w
  obtain ⟨hp,pd⟩ := predict norm (a := 16) le_rfl hs.1 (accurate norm pr hs.1 c)
  obtain ⟨hw,ht,wd⟩ := correct norm (a := 32) (by norm_num) hs.1 hs.2 (accurate norm pr hp c)
  refine ⟨hp,⟨hw,ht⟩,fun u hu => ?_⟩
  have r := norm.relative b c hs.1 hp (Valid.feasible (z := w.z) hw)
  have f := pd w.z hw.feasible
  have d := wd u hu
  change cost (gradient A b c p) p w.z - cost (gradient A b c s.z) p w.z ≤
    divergence A 16 s.z p + divergence A 16 p w.z at r
  change cost (gradient A b c s.z) p w.z ≤
      divergence A (2*16) s.z w.z - divergence A 16 p w.z - divergence A 16 s.z p + _ at f
  change cost (gradient A b c p) w.z u ≤
      divergence A 32 s.z u - divergence A 32 w.z u - divergence A 32 s.z w.z +
        32*(kl s.t u.y - kl w.t u.y) + _ at d
  have g : cost (gradient A b c p) p u =
      cost (gradient A b c p) p w.z + cost (gradient A b c p) w.z u := by
    simp only [cost,dotProduct_sub]
    ring
  rw [show (2:ℝ)*16 = 32 by norm_num] at f
  rw [← gap,g,potential,potential]
  linarith

end RAMLib.BoxSimplex
