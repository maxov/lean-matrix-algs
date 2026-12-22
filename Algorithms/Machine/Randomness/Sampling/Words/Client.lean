module

public import Algorithms.Machine.Randomness.Sampling.Words.Shared
public import Algorithms.Foundations.Probability.Uniform
public import Algorithms.Machine.Randomness.Sampling.Meter
public import Algorithms.Machine.RAM.Clock

/-! A finite random buffer followed by any clocked algebraic program.
The program may inspect a data-dependent number of cells. The source
is charged for every cell generated, including any unused suffix. -/
@[expose] public section
namespace RAMLib.Words
open Cslib GenericRAM GenericRAM.Algebraic
noncomputable section

export RAMLib.Random (miss)

abbrev Output := List (ℕ ⊕ ℝ)

structure Client (r : ℕ) where
  front : Output
  program : GenericRAM.Program real r
  fuel : ℕ
  base : ℕ
  count : ℕ
  bits : ℕ

namespace Client
variable {r w T Q : ℕ} (c : Client r) (src : Source)

def source (w : ℕ) := run src w c.base c.count c.bits

def entry (t : State) : GenericRAM.State real r := ⟨0,shared c.front t⟩

def work (w : ℕ) : WordRAM.RandCfg 11 → ℕ
  | .halted _ t => time src c.count c.bits + Clock.spent w c.program c.fuel (c.entry t)
  | _ => time src c.count c.bits

def Returns (w : ℕ) (ok : Output → Prop) (cfg : WordRAM.RandCfg 11) : Prop :=
  ∃ t out j, cfg = .halted 0 t ∧ ExecutesSlice w c.program (c.entry t) out j ∧
    j ≤ c.fuel ∧ ok out

/-- A single joint event covers correctness, execution through halt and
the time limit. The mean charges failed runs too. The two workspace charges
cover the source buffer and changes to the consumer input. -/
structure Guarantee (w T Q : ℕ) (δ : ℝ) (ok : Output → Prop) : Prop where
  queries : (c.source src w).IsQueryBounded Q
  allowed : OracleComp.QueriesSatisfy (· = bound src c.bits) (c.source src w)
  meanQueries : (Meter.record (c.source src w) 0).expectReal (fun a => (a.2 : ℝ)) ≤ (Q:ℝ)
  meanTime : (c.source src w).expectReal (fun a => (c.work src w a : ℝ)) ≤ (T:ℝ)
  time : ∀ cfg, c.work src w cfg ≤ T
  space : ∀ cfg ∈ (c.source src w).support, ∃ t, cfg = .halted 0 t ∧
    Written c.base c.count c.bits (start c.base c.count c.bits) t ∧
    Clock.Space w c.program c.fuel (c.entry t) c.fuel
  failure : (c.source src w).expectReal (fun a => miss (c.Returns w ok a)) ≤ δ

/-- Transfer any event on the final source state. The event can include
properties of intermediate states of a deterministic client. -/
theorem event {δ : ℝ}
    (fit : WordRAM.Fits w (c.base+c.count)) (wide : WordRAM.Fits w (2^c.bits))
    (good : Buffer c.count c.bits → Prop)
    (law : Random.mean (fun x => miss (good x)) ≤ δ)
    (ok : WordRAM.RandCfg 11 → Prop)
    (success : ∀ t, Written c.base c.count c.bits (start c.base c.count c.bits) t →
      good (words c.base c.count c.bits t) → ok (.halted 0 t)) :
    (c.source src w).expectReal (fun a => miss (ok a)) ≤ δ := by
  have halt := (supply src fit wide).2.2.1
  rw [← payoff src fit wide] at law
  refine le_trans (ProbComp.expectReal_mono_on_support ?_) law
  intro cfg hc
  obtain ⟨t,rfl,h⟩ := halt cfg hc
  simp only [observe,miss]
  split_ifs with done valid valid
  · exact le_rfl
  · exact zero_le_one
  · exact (done (success t h valid)).elim
  exact le_rfl

theorem verify {δ : ℝ} {ok : Output → Prop}
    (fit : WordRAM.Fits w (c.base+c.count)) (wide : WordRAM.Fits w (2^c.bits))
    (workBound : time src c.count c.bits + c.fuel ≤ T) (calls : queries src c.count c.bits ≤ Q)
    (good : Buffer c.count c.bits → Prop)
    (law : Random.mean (fun x => miss (good x)) ≤ δ)
    (run : ∀ t, Written c.base c.count c.bits (start c.base c.count c.bits) t →
      good (words c.base c.count c.bits t) →
      ∃ out j, ExecutesSlice w c.program (c.entry t) out j ∧ j ≤ c.fuel ∧ ok out) :
    c.Guarantee src w T Q δ ok := by
  obtain ⟨q,a,halt,_⟩ := supply src fit wide
  have cost (cfg) : c.work src w cfg ≤ T := by
    unfold work
    split
    · exact (Nat.add_le_add_left (Clock.spent_le ..) _).trans workBound
    exact (Nat.le_add_right ..).trans workBound
  refine ⟨q.mono calls,a,Meter.expected (q.mono calls),?_,cost,?_,?_⟩
  · exact (ProbComp.expectReal_mono_on_support (p := c.source src w)
      (fun cfg _ => Nat.cast_le.mpr (cost cfg))).trans (ProbComp.expectReal_const ..).le
  · intro cfg hc
    obtain ⟨t,rfl,h⟩ := halt cfg hc
    exact ⟨t,rfl,h,Clock.space _ _ _ _⟩
  apply c.event src fit wide good law
  intro t h valid
  obtain ⟨out,j,e,le,ok⟩ := run t h valid
  exact ⟨t,out,j,rfl,e,le,ok⟩

end Client
end
end RAMLib.Words
