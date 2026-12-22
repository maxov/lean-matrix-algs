module

public import Algorithms.Foundations.Optimization.Weights

/-! Measure the oracle replies and successful updates of a multiplicative
weights run. The first certificate stops the loop, with no final update. -/
@[expose] public section
noncomputable section
namespace RAMLib.Weights
variable {I X Y : Type} (reply : (I → ℝ) → Y ⊕ X) (gain : X → I → ℝ)
  (mix : ℕ → X → X → X) (initial : X) (η : ℝ)
  (ask : (I → ℝ) → ℕ) (commit : ℕ → X → X → ℕ)

/-- Sum of charges on the successive states before each response.
The initial vectors are supplied by the caller. -/
def work : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let prev := work n
    match play reply gain mix initial η n with
    | .inl _ => prev
    | .inr (w,z) => prev + ask w + (reply w).elim (fun _ => 0) (commit n z)

theorem work_le {a c : ℕ} (ha : ∀ w, ask w ≤ a) (hc : ∀ k z x, commit k z x ≤ c) (n : ℕ) :
    work reply gain mix initial η ask commit n ≤ n*(a+c) := by
  induction n with
  | zero => simp [work]
  | succ n ih =>
    rw [work,Nat.succ_mul]
    dsimp only
    rcases play reply gain mix initial η n with y|⟨w,z⟩
    · exact ih.trans (Nat.le_add_right _ _)
    dsimp only
    rw [Nat.add_assoc]
    refine Nat.add_le_add ih (Nat.add_le_add (ha w) ?_)
    cases reply w with
    | inl y => exact Nat.zero_le _
    | inr x => exact hc n z x

/-- With a certificate-free oracle and fixed prices the bound is exact. -/
theorem work_eq {a c : ℕ} (ha : ∀ w, ask w = a) (hc : ∀ k z x, commit k z x = c)
    (always : ∀ w, ∃ x, reply w = .inr x) (n : ℕ) :
    work reply gain mix initial η ask commit n = n*(a+c) ∧
      ∃ w z, play reply gain mix initial η n = .inr (w,z) := by
  induction n with
  | zero => simp [work,play]
  | succ n ih =>
    obtain ⟨eq,w,z,p⟩ := ih
    obtain ⟨x,h⟩ := always w
    simp [work,play,eq,p,h,ha,hc,Nat.succ_mul,add_assoc]

end RAMLib.Weights
