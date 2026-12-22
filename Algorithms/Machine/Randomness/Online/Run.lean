module
public import Algorithms.Machine.Randomness.Sampling.Words.Shared
public import Algorithms.Machine.Randomness.Sampling.Adaptive

/-! A clocked machine with independent requests to Frontier's flat WordRAM.
One request runs the single-word source through halt, then transfers the word.
A short clock stops before the request. A failed transition is charged the
remaining budget, so a finite uniform bound on expected work also rules out
positive probability of faults. -/
@[expose] public section
namespace RAMLib.Online
open Cslib
noncomputable section

structure Source where
  kind : Words.Source
  width : ℕ
  bits : ℕ
  fits : 2^bits < 2^width

namespace Source
variable (s : Source)

abbrev Digit := Fin (2^s.bits)
def cost := Words.time s.kind 1 s.bits
def calls := Words.calls s.kind s.bits

def request : ProbComp s.Digit :=
  (fun cfg => Words.observe 0 1 s.bits cfg 0) <$> Words.run s.kind s.width 0 1 s.bits

theorem valid : WordRAM.Fits s.width (0+1) :=
  (show 1 ≤ 2^s.bits from Nat.two_pow_pos _).trans_lt s.fits

theorem law (f : s.Digit → ℝ) : s.request.expectReal f = Random.mean f := by
  rw [request,ProbComp.expectReal_map]
  refine (Words.payoff s.kind s.valid s.fits (fun x => f (x 0))).trans ?_
  let e : Words.Buffer 1 s.bits ≃ s.Digit :=
    ⟨fun x => x 0,fun j _ => j,fun x => funext (fun i => congrArg x (Subsingleton.elim _ _)),fun _ => rfl⟩
  exact Random.mean_equiv e (fun _ => rfl)

theorem bounded : s.request.IsQueryBounded s.calls ∧
    OracleComp.QueriesSatisfy (· = Words.bound s.kind s.bits) s.request := by
  obtain ⟨b,a,_⟩ := Words.supply s.kind s.valid s.fits
  simp only [Words.queries,mul_one] at b
  exact ⟨(OracleComp.isCostBounded_map_iff ..).mpr b,(OracleComp.queriesSatisfy_map_iff ..).mpr a⟩

theorem calls_le : s.calls ≤ s.cost := by
  unfold calls cost Words.time
  cases s.kind <;> simp [Words.calls,Words.per]; omega

end Source

variable {σ α : Type}

/-- The deterministic prefix before a request can be arbitrarily long,
and the continuation depends on the digit actually returned. -/
inductive Action (s : Source) (σ α : Type)
  | next (state : σ)
  | draw (resume : s.Digit → σ)
  | halt (value : α)
  | fault

structure Trace (α : Type) where
  result : Option α
  time : ℕ
  draws : ℕ

def Trace.charge (t d : ℕ) (x : Trace α) : Trace α :=
  ⟨x.result,t+x.time,d+x.draws⟩

def timeout (t : ℕ) : Trace α := ⟨none,t,0⟩

variable {s : Source} (step : σ → Action s σ α)

def run : ℕ → σ → ProbComp (Trace α)
  | 0, _ => pure (timeout 0)
  | t+1, x =>
    match step x with
    | .next y => Trace.charge 1 0 <$> run t y
    | .draw k =>
      if s.cost ≤ t then
        s.request >>= fun j => Trace.charge (s.cost+1) 1 <$> run (t-s.cost) (k j)
      else pure (timeout (t+1))
    | .halt v => pure ⟨some v,1,0⟩
    | .fault => pure (timeout (t+1))
termination_by t _ => t

theorem allowed (t : ℕ) (x : σ) :
    OracleComp.QueriesSatisfy (· = Words.bound s.kind s.bits) (run step t x) := by
  induction t using Nat.strong_induction_on generalizing x with
  | ind t ih =>
    cases t with
    | zero => rw [run]; exact .pure _
    | succ t =>
      rw [run]
      cases step x with
      | halt | fault => exact .pure _
      | next y => exact (OracleComp.queriesSatisfy_map_iff ..).mpr (ih t (by omega) _)
      | draw k =>
        dsimp only
        split
        · apply s.bounded.2.bind
          intro j
          exact (OracleComp.queriesSatisfy_map_iff ..).mpr (ih _ (by omega) _)
        exact .pure _

end
end RAMLib.Online
