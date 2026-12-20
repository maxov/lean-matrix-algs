import NonuniformCut.EndToEnd
import NonuniformCut.Graph

/-!
Run with `lake env lean NonuniformCut/Examples.lean`.
The tests call the actual rational sampler and threshold sweep.
-/
open SC Finset
namespace SC.Examples

def path (x : Fin 3) (i : Fin 2) : ℚ := if i.val < x.val then 1 else 0

def cap (x y : Fin 3) : ℚ :=
  if x = 0 ∧ y = 1 then 1 else if x = 1 ∧ y = 2 then 4 else 0

def dem (x y : Fin 3) : ℚ := if x = 0 ∧ y = 2 then 1 else 0

def allPlus (v : Fin 3 → Fin 2 → ℚ) : Seed v :=
  (fun _ => true, fun _ => true)

#guard (rationalScales (distances path)).card == 1
#guard (List.finRange 3).map (fastSampler path (allPlus path)) == [0, 1/64, 1/32]
#guard roundCut path cap dem (allPlus path) == ({1,2} : Finset (Fin 3))

-- The two edges cancel on this seed. A trial with no positive-demand
-- threshold returns the empty cut. The success theorem is probabilistic.
#guard roundCut path cap dem (fun i => decide (i = 0), fun _ => true) == ∅

-- Tied scores must stay together, even below zero. Equal ratios choose the
-- smallest threshold. Constant scores and zero demand have no candidate.
#guard rationalSweep cap dem ![-2, -2, 1] == ({2} : Finset (Fin 3))
#guard rationalSweep dem dem ![-2, -1, 1] == ({1,2} : Finset (Fin 3))
#guard rationalSweep cap dem (fun _ => -1) == ∅
#guard rationalSweep cap (fun _ _ => 0) ![-2, -1, 1] == ∅

-- Orthogonal steps of lengths 1 and 64 create two active scales.
def wide (x : Fin 3) (i : Fin 2) : ℚ :=
  path x i * (if i = 0 then 1 else 64)
#guard (rationalScales (distances wide)).card == 2
#guard (List.finRange 3).map (fastSampler wide (allPlus wide)) == [1/2, 33/64, 4225/64]
#guard roundCut wide cap dem (allPlus wide) == ({1,2} : Finset (Fin 3))

-- An enormous mesh size is used arithmetically, never as a loop bound.
#guard fastScore (distances wide) 1 (10^80) (fun i => (i.val : ℚ)) 0 == 1/2

-- The full computation, starting from the Gram matrix of the three path
-- vectors. The first pivot is zero. The two identical trials also test ties.
def Q (x y : Fin 3) : ℚ := (min x.val y.val : ℕ)
def seeds (_ : Fin 2) : GramSeed Q := (fun _ => true, fun _ => true)
#guard roundGram Q cap dem seeds == ({1,2} : Finset (Fin 3))

-- The flattened input to fromBits is a Boolean array for each trial.
#guard tapeLength Q == 3
#guard fromBits Q cap dem (m := 1) (fun _ _ => true) == ({1,2} : Finset (Fin 3))

-- Two capacity components. Even without trials the first is a free cut.
def broken (x y : Fin 3) : ℚ := if x = 1 ∧ y = 0 then 1 else 0
#guard freeCut broken dem == some ({0,1} : Finset (Fin 3))
#guard run broken dem Q (m := 0) (fun _ _ => false) == ({0,1} : Finset (Fin 3))
#guard freeCut cap dem == none
#guard tolerance cap dem == 1

-- A normalized rank-one solution of cost one, also optimal on the path.
def opt (x y : Fin 3) : ℚ := if x = 0 ∨ y = 0 then 0 else 1
#guard gramCost dem opt == 1
#guard gramCost cap opt == 1
#guard run cap dem opt (m := 1) (fun _ _ => true) == ({1,2} : Finset (Fin 3))

-- Singular fractional matrix with a negative off-diagonal.
def signedGram (x y : Fin 2) : ℚ := if x = y then 2/3 else -2/3
#guard (List.finRange 2).all fun x => (List.finRange 2).all fun y =>
  (∑ i, (factor signedGram).2 x i * (factor signedGram).2 y i) == signedGram x y

-- The oriented edge list has two parallel edges, a reversed edge and
-- a loop. The loop contributes zero and each crossing is counted once.
noncomputable def multi : GraphAlgorithms.Graph 2 4 where
  src := ![0, 0, 1, 0]
  dst := ![1, 1, 0, 0]
  weight := ![1, 2, 3, 5]
  nonneg := by intro e; fin_cases e <;> norm_num

example : cost (graphWeights multi) (cut {0}) = 6 := by
  rw [graph_cut_cost]
  norm_num [GraphAlgorithms.Cut.capacity, Fin.sum_univ_succ, multi]

end SC.Examples
