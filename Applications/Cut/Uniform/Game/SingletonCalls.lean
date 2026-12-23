import Applications.Cut.Uniform.Game.ExactWork
import Applications.Cut.Uniform.Reference.Theory.SingleWork

/-! All reached calls of the singleton policy. No routing layout or
sparse-solve price is needed for these dense executions. -/
namespace UniformCut.Game
open Sides RealCut Observed Work GraphAlgorithms.Electrical
open MatrixAlgorithms Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

variable {n m q w : ℕ} {T L : Type} {src dst : Fin m → Fin n}
  {G : Graph (List.finRange n) (List.finRange m) src dst}

local notation "vs" => List.finRange n
local notation "es" => List.finRange m

local notation "K" => singletonK vs es
local notation "N" => limit es vs K
local notation "prec" => precision (List.length vs) 13

def SingletonCalls (G : Graph vs es src dst) (hn : 2 ≤ (vs).length)
    (u : Vec m) (i : Fin n) (c : ℕ)
    (out : (ℕ → Draw (Fin n)) → Option (Side ℝ vs)) : Prop :=
  ∃ B : Tape.Engine G (Fin m ⊕ Fin n) (Tape.Labels es vs K),
    B.u = u ∧ B.K = K ∧
    let start := Tape.initial es vs (singleton vs hn) K i
    let tape := Tape.rounded vs (72*prec c) (Tape.accuracy vs es (tolerance (prec c)))
    ∀ z, out z = B.output (MatchTurn.experiment (Fin n) (vs).length 13 c (tolerance (prec c)))
      N start (tape z) ∧
      ∀ w, Cslib.WordRAM.logWidth 10
        (volume n m n (SparseTests.entries es src dst [()] singleOwner).length 13 c) ≤ w →
      Cslib.WordRAM.logWidth 10 (exactVolume n m (prec c)) ≤ w →
      Exact B [()] singleOwner N 13 c (tolerance (prec c)) start (tape z) w
        (640000*(43+c)^2*(n+m)*n^65 + N*exactCost n m (prec c))

theorem singleton_calls (hn : 2 ≤ (vs).length) (density : m ≤ n^2) (cap : N ≤ 5*n^39)
    {u : Vec m} {i : Fin n} {c : ℕ} {out : (ℕ → Draw (Fin n)) → Option (Side ℝ vs)}
    (prod : Tape.Produced G u vs (singleton vs hn) K i (72*prec c) (6*prec c) (tolerance (prec c)) out) :
    SingletonCalls G hn u i c out := by
  obtain ⟨B,bj,bq,bu,bb,bk,eq⟩ := prod
  have lay := singleLayout G hn
  have scale := single_scale hn
  have lim : N ≤ 5*((vs).length^13)^3 := by
    rw [← pow_mul,List.length_finRange]
    exact cap
  have levels : [()].length ≤ (vs).length^13 := (bits_pos _).trans_le scale
  have cost := (budget_for G lay 13 c ((vs).length^13) hn scale lim levels 0 0
    (Nat.zero_le _) (Nat.zero_le _)).2
  let start := Tape.initial es vs (singleton vs hn) K i
  let tape := Tape.rounded vs (72*prec c) (Tape.accuracy vs es (tolerance (prec c)))
  refine ⟨B,bu,bk,fun z => ⟨eq z,?_⟩⟩
  intro w wide space
  have measured := countdown B lay bj bq bb start 13 c (tolerance (prec c)) (tape z)
    density wide
  rw [bk] at measured
  obtain ⟨a,calls,le⟩ := measured
  refine Measured.exact B [()] singleOwner N 13 c (tolerance (prec c)) start (tape z) ?_ space
  refine ⟨a,calls,le.trans ((Nat.mul_le_mul_left 64 cost).trans ?_)⟩
  rw [List.length_finRange,List.length_finRange,← pow_mul]
  exact le_of_eq (by ring)

end
end UniformCut.Game
