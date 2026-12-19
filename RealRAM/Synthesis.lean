import RealRAM.RichardsonProof
import RealRAM.CallTrace

namespace RealRAM
noncomputable section

namespace Library
open VectorAdd Bilinear

def pairs := VectorAdd.inputs
def sumOut := VectorAdd.outputs
def twiceOut := vectorLayout 4
def scalarOut := scalarLayout 4
def add := (atBanks 1 2 3 (by decide)).realize
def dot := (Dot.algorithm 1 2 4 (by decide) (by decide) (by decide)).realize
def second := (atBanks 3 2 4 (by decide)).realize
def twice := second.comp first.realize
def squared {F : Family} (A : Operator F 0) :=
  Dot.square.realize.comp A.matVec.realize

theorem twice_eq : sum ∘ intermediate = VectorAdd.twice := by
  funext a
  simp [sum,intermediate,VectorAdd.twice,two_mul,add_assoc,Pi.add_def]

def twiceRealized : Realization pairs twiceOut (GraphOf VectorAdd.twice) false :=
  (twice.impl.view _ _ (by
    rintro x y _ _ _ _ h hy
    exact ⟨y,twice_eq ▸ h,hy⟩)).realize
end Library

/-- Closed, deterministic fragment. An explicit certified rule takes precedence.
The fallback uses only the existing bounded proof search. -/
macro "ram_synth" : tactic => `(tactic|
  first
  | exact Richardson.construct _
  | exact Richardson.update _ (Richardson.allocate true)
  | exact (Shared.plan _ Shared.reuse).lower
  | exact Library.squared _
  | exact Library.add
  | exact Library.add.impl.computable
  | exact Library.dot.impl.computable
  | exact Library.twiceRealized.impl.computable
  | exact Library.dot
  | exact Library.twiceRealized
  | exact Richardson.denseWithin
  | exact Richardson.sparseWithin
  | ram_time
  | fail "ram_synth: no registered rule for this relation and layout")

macro "ram_synth" " using " rule:term : tactic => `(tactic| exact $rule)

macro "ram_bound" : tactic => `(tactic|
  first
  | rfl
  | omega
  | (ring_nf; omega)
  | (apply Finset.sum_le_sum; intros; omega)
  | (simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring_nf; omega)
  | (apply max_le <;> omega)
  | (apply Nat.mul_le_mul <;> omega))

macro "ram_bound" " with " c:num " from " h:term : tactic => `(tactic|
  apply ComputableWithin.bigO $h _ _ $c
  intro x
  ram_bound)

/-- Inspect the linked program. The stronger Richardson diagnostic below
prints the symbolic bound without normalizing all of Nat arithmetic. -/
macro "#ram_plan " p:term : command => `(
  #check ($p).impl.correct
  #reduce ($p).impl.program)

macro "#ram_richardson " s:term : command => `(
  #check Richardson.counts $s (Richardson.allocate true)
  #reduce (Richardson.schedule $s (Richardson.allocate true)).trace
  #reduce (Richardson.allocate true).bank
  #print Richardson.work
  #check Richardson.exactBudget $s
  #check Richardson.envelope $s
  #ram_plan Richardson.construct $s)

end
end RealRAM
