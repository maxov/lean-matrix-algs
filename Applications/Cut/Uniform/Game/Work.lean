import Applications.Cut.Uniform.Game.FrameWork

/-! Actual instructions through halt for both programs at each active
slot. The stage index decreases, matching the supplied draws. -/
namespace UniformCut.Game
open Sides RealCut Observed SparseTests SparseTests.RAM Work
open MatrixAlgorithms Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

variable {n m q w : ℕ} {T L : Type} {src dst : Fin m → Fin n}
  {G : Graph (List.finRange n) (List.finRange m) src dst}
  {test : Fin q → Side ℝ (List.finRange n)} {ls : List L}
  {owner : L → Fin n → Option (Fin q)}

variable (B : Tape.Engine G (Fin m ⊕ Fin q) T)
  (lay : Layout (List.finRange n) (List.finRange q) test ls owner)
  (bj : B.js = RealCut.tests (List.finRange m) (List.finRange q))
  (bq : B.q = Persistent.tests (List.finRange n) (List.finRange m) src dst B.u test)
  (bb : B.base = uniform (List.finRange m))

local notation "xs" => entries (List.finRange m) src dst ls owner
local notation "vs" => List.finRange n
local notation "es" => List.finRange m
local notation "is" => List.finRange q

theorem step {i : ℕ} (p : Experiment (Draw (Fin n)) (Fin n))
    (s : State n m q T) (z : ℕ → Draw (Fin n)) (N : ℕ) (lt : i < N) :
    B.stage p N s z i = B.turn p (B.stage p N s z (i+1)) (z i) := by
  induction N generalizing s with
  | zero => omega
  | succ k ih =>
    by_cases h : i = k
    · subst i
      rw [B.start,Tape.Engine.stage,ite_eq_right (by omega),B.start]
    rw [Tape.Engine.stage,ite_eq_right (by omega),Tape.Engine.stage,ite_eq_right (by omega)]
    exact ih _ (by omega)

def Measured (B : Tape.Engine G (Fin m ⊕ Fin q) T)
    (ls : List L) (owner : L → Fin n → Option (Fin q)) (N d c : ℕ) (τ : ℝ)
    (s : State n m q T) (z : ℕ → Draw (Fin n)) (w budget : ℕ) : Prop :=
  let u := B.stage (MatchTurn.experiment (Fin n) (vs).length d c τ) N s z
  ∃ steps : Fin N → ℕ, (∀ i : Fin N, Calls B ls owner d c τ (u (i.val+1)) (u i) (z i) w (steps i)) ∧
    ∑ i, steps i ≤ budget

include lay bj bq bb in
theorem countdown (s : State n m q T) (d c : ℕ) (τ : ℝ) (z : ℕ → Draw (Fin n))
    (density : m ≤ n^2)
    (wide : Cslib.WordRAM.logWidth 10 (volume n m q (xs).length d c) ≤ w) :
    let N := Observed.limit es is B.K
    Measured B ls owner N d c τ s z w (64*totalCost vs es src dst is ls owner B.K d c 0 0) := by
  let p := MatchTurn.experiment (Fin n) (vs).length d c τ
  let N := Observed.limit es is B.K
  let state := B.stage p N s z
  have each (i : Fin N) : ∃ j, Calls B ls owner d c τ (state (i.val+1)) (state i) (z i) w j ∧
      j ≤ overhead n m q (xs).length d c := by
    unfold state
    rw [step B p s z N i.isLt]
    exact call B lay bj bq bb _ d c τ (z i) density wide
  choose j spec bound using each
  have hn := B.n
  rw [List.length_finRange] at hn
  refine ⟨j,spec,?_⟩
  have same : (RealCut.tests es is).length = m+q := by simp [RealCut.tests]
  let cost := callCost n m (m+q) (xs).length (perCallSolves vs d c) d c 0
  have scalar : (∑ i, j i) ≤ N*(64*cost) := by
    have le := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => (bound i).trans (overhead_le (by omega : 2 ≤ n) d c (perCallSolves vs d c) 0))
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using le
  refine scalar.trans ?_
  dsimp only [totalCost]
  rw [same,List.length_finRange,List.length_finRange,← mul_assoc,mul_comm N,mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_add_left ..)

include lay bj bq bb in
theorem near_linear (s : State n m q T) (d c : ℕ) (τ : ℝ) (z : ℕ → Draw (Fin n))
    (density : m ≤ n^2) (hd : 1 ≤ d) (ne : is ≠ [])
    (top : B.K ≤ ((bits n ^ d : ℕ) : ℝ)) (levels : ls.length ≤ bits n ^ d)
    (wide : Cslib.WordRAM.logWidth 10 (volume n m q (xs).length d c) ≤ w) :
    Measured B ls owner (Observed.limit es is B.K) d c τ s z w
      (640000 * (3*d+c+4)^2 * (n+m) * (bits n ^ d)^5) := by
  obtain ⟨j,h,bound⟩ := countdown B lay bj bq bb s d c τ z density wide
  have le := (Work.budget G lay d c hd B.n (by simpa) ne B.lower (by simpa using top)
    (by simpa) 0 0 (Nat.zero_le _) (Nat.zero_le _)).2
  refine ⟨j,h,bound.trans ((Nat.mul_le_mul_left 64 le).trans ?_)⟩
  rw [List.length_finRange,List.length_finRange]
  exact le_of_eq (by ring)

end
end UniformCut.Game
