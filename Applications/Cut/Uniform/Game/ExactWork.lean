import Applications.Cut.Uniform.Game.ExactCalls

/-! Attach the dense executions to the same sequence of live calls as
the pricing and update bound. Each run starts with its own input frame. -/
namespace UniformCut.Game
open Sides RealCut Observed Work GraphAlgorithms.Electrical
open MatrixAlgorithms Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

variable {n m q w : ℕ} {T L : Type} {src dst : Fin m → Fin n}
  {G : Graph (List.finRange n) (List.finRange m) src dst}

local notation "vs" => List.finRange n
local notation "es" => List.finRange m

variable (B : Tape.Engine G (Fin m ⊕ Fin q) T)
  (ls : List L) (owner : L → Fin n → Option (Fin q))
  (N d c : ℕ) (τ : ℝ) (s : State n m q T) (z : ℕ → Draw (Fin n))

def Exact (w budget : ℕ) : Prop :=
  let u := B.stage (MatchTurn.experiment (Fin n) (vs).length d c τ) N s z
  ∃ a b : Fin N → ℕ, (∀ i : Fin N,
    Calls B ls owner d c τ (u (i.val+1)) (u i) (z i) w (a i) ∧
    Solves B (u (i.val+1)) d c τ (z i) w (b i)) ∧
    ∑ i, (a i+b i) ≤ budget

theorem Measured.exact {budget : ℕ}
    (h : Measured B ls owner N d c τ s z w budget)
    (wide : Cslib.WordRAM.logWidth 10 (exactVolume n m (precision (vs).length d c)) ≤ w) :
    Exact B ls owner N d c τ s z w (budget + N*exactCost n m (precision (vs).length d c)) := by
  let u := B.stage (MatchTurn.experiment (Fin n) (vs).length d c τ) N s z
  obtain ⟨a,ha,bound⟩ := h
  choose b hb le using fun i : Fin N => solves B (u (i.val+1)) d c τ (z i) wide
  refine ⟨a,b,fun i => ⟨ha i,hb i⟩,?_⟩
  rw [Finset.sum_add_distrib]
  apply Nat.add_le_add bound
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    List.length_finRange] using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => le i))

end
end UniformCut.Game
