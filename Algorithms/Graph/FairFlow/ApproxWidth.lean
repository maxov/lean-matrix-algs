import Algorithms.Graph.FairFlow.OnlineCost

/-! Choose the width for the input, compiled code and the last scratch
address. A caller may reserve more storage for the local routine. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Traversal MatrixAlgorithms
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
    {G : Network V E} {game : Block} {R extra : ℕ}
local notation "N" => Fintype.card V
local notation "B" => G.autoBits

def approxSpace (G : Network V E) (extra : ℕ) :=
  finishLimit G.hierarchyBase (Fintype.card V) G.autoBits + extra

local notation "Builder" => Cslib.GenericRAM.Code Cslib.GenericRAM.Algebraic.real 25

def widthUsing (G : Network V E) (code : Builder) (limit : ℕ) :=
  max (inputWidth G.autoBits (Fintype.card V) (Fintype.card E))
    (Nat.log2 (max limit (withSigns (finishUsing code)).size)+1)

omit [DecidableEq E] [DecidableEq V] in
theorem widthUsing_fits (G : Network V E) (code : Builder) (limit : ℕ) :
    max limit (withSigns (finishUsing code)).size < 2^G.widthUsing code limit :=
  Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (le_max_right ..))

def approxWidth (G : Network V E) (game : Block) (extra : ℕ) :=
  G.widthUsing (fromGraph game) (G.approxSpace extra)

def CompiledUsing (G : Network V E) (code : Builder) (R limit : ℕ) :=
  let n := Fintype.card V
  let b := G.autoBits
  G.RunUsing code R (G.widthUsing code limit) (le_max_left ..) ∧
    G.approxTime R ≤ (2^27*b^4+256*R*b^2)*(n+2*Fintype.card E+1)

def Compiled (G : Network V E) (game : Block) (R extra : ℕ) :=
  G.CompiledUsing (fromGraph game) R (G.approxSpace extra)

theorem compile_using {code : Builder} {limit : ℕ}
    (space : finishLimit G.hierarchyBase N B ≤ limit)
    (build : limit < 2^G.widthUsing code limit →
      BuildRows G.solverGraph G.solverOrder B G.tableStart (directory G.tableStart B N)
        (G.widthUsing code limit) R limit code) :
    G.CompiledUsing code R limit := by
  have fits := G.widthUsing_fits code limit
  have room := (le_max_left ..).trans_lt fits
  exact ⟨online_using (le_max_left ..) ((le_max_right ..).trans_lt fits) (build room)
    space room,G.approxTime_le R⟩

theorem compile_approximator
    (mask : LocalMask G.solverGraph G.solverOrder B G.tableStart (directory G.tableStart B N)
      (G.approxWidth game extra) R (G.approxSpace extra) game) :
    G.Compiled game R extra := by
  apply compile_using (Nat.le_add_right ..)
  exact fun room => mask.buildRows ((le_max_left ..).trans (Nat.le_add_right ..)) room

/-- No game is reachable when every surviving edge is a loop. -/
theorem loops_approximator (G : Network V E)
    (loops : ∀ e, G.cap e ≠ 0 → G.src e = G.dst e) : G.Compiled .skip 0 0 := by
  apply compile_approximator
  intro ps l d A u xs ys s x call
  have same (e : ↥(live G.cap)) : G.solverGraph.src e = G.solverGraph.dst e :=
    loops _ ((mem_live _ _).mp ((orderPerm G.liveOrder) e).property)
  have zero : G.solverGraph.weight (last id ps) x.vertices = 0 := by
    simp [weight,rootWeight,degree,same]
  exact (call.positive.ne' zero).elim

end GraphAlgorithms.Congestion.Network
