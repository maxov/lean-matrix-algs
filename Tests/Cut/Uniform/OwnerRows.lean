import Applications.Cut.Uniform.Reference.BranchBudget
import Algorithms.Graph.Incidence.WeightedAt
import Algorithms.Graph.Examples.Theory.Path

/-! A constant row contributes no owners. Two identical separating
rows contribute distinct owners at their respective levels. -/
noncomputable section
namespace UniformCut.Checks
open Routing.Partitions SparseTests GraphAlgorithms.Electrical
open MatrixAlgorithms Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

private abbrev rows : List (Fin 4 → Fin 4) :=
  [fun _ => 0, ![0,0,3,3], ![0,0,3,3]]

example : countTests rows = 4 := by decide

example (v : Fin 4) : numbered rows 0 v = none := by
  have eq : (rows.get 0) v = 0 := rfl
  have empty : ¬ valid rows (0,0) := by decide
  simp only [numbered,owner,eq,dite_eq_right empty,Option.map_none]

example {s : D} (h : OutputsSlice s.mem 16
      (rows.flatMap (GraphAlgorithms.Congestion.Refinement.row (Fintype.equivFin (Fin 4)))))
    (orig : OutputsSlice s.mem 96 path.network.rawCells) :
    let a := Owners.input path.network.indexed (physical rows)
    ∃ t, ExecWithin (M := real) 40 (packRows 4 3 3 16 80 96) s t 1214 ∧
      Owners.Packed 40 a t ∧
      ∀ j, 92 ≤ j → t.mem j = s.mem j := by
  have space : Space (Fintype.card (Fin 4)) (Fintype.card (Fin 3)) rows.length 16 80 96 40 := by
    rw [Fintype.card_fin,Fintype.card_fin]
    constructor <;> decide
  have run := packRows_spec rows path.network.indexed h orig space
  have dim : Fintype.card (Fin 4) = 4 := by decide
  have edges : Fintype.card (Fin 3) = 3 := by decide
  have same : packRows (Fintype.card (Fin 4)) (Fintype.card (Fin 3)) rows.length 16 80 96 =
      packRows 4 3 3 16 80 96 := by rw [dim,edges]; rfl
  dsimp only at run
  rw [same,show packTime (Fintype.card (Fin 4)) (Fintype.card (Fin 3)) rows.length = 1214 by decide,
    show 80+rows.length*Fintype.card (Fin 4) = 92 by decide] at run
  exact run

/-- The duplicate levels and complementary sides all tie on the unit path. -/
example : Order.firstMin (fun _ : Fin 4 => (1:ℝ)/2) (by decide) = 0 := by
  simp [Order.firstMin,Order.entries,List.ofFn_succ,RAMLib.Sequence.lower]

example {s : D} (u : Vec 3) (data : Holds s 128 u)
    (packed : Owners.Packed 40 (Owners.input path (numbered rows)) s) :
    let a := Owners.input path (numbered rows)
    let test := sideAt rows (show Fintype.card (Fin 4) = (List.finRange 4).length by simp)
    ∃ t, ExecWithin (M := real) 40 (Owners.choose 4 3 3 128) s t 1073 ∧
      Owners.Packed 40 a t ∧ Owners.Selected a u t ∧ Owners.Indicator a test t ∧
      real.validMove 40 (t.regs 8) = true ∧
      ∀ j, 102 ≤ j → t.mem j = s.mem j := by
  have lay := numbered_layout rows
    (show Fintype.card (Fin 4) = (List.finRange 4).length by simp)
  exact Owners.choose_spec packed data lay (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- The first quote leaves the selected index and all three clipped
weights in place. Its budget allows the maximum number of blocks. -/
example {s : D} (u : Vec 3) (data : Holds s 128 u)
    (packed : Owners.Packed 40 (Owners.input path (numbered rows)) s)
    (selected : Owners.Selected (Owners.input path (numbered rows)) u s) :
    let a := Owners.input path (numbered rows)
    ∃ t, ExecWithin (M := real) 40 (Pricing.first 4 3 3 128) s t 14409 ∧
      Pricing.FirstResult 40 128 a u t ∧ t.regs 8 = s.regs 8 ∧
      ∀ j, j < 131 → t.mem j = s.mem j :=
  Pricing.first_spec packed selected data (by decide) (by decide) (by decide)

/-- The first rate system on four vertices and three edges keeps the
test index and all resident arrays. Four instructions protect the index and price pointer. -/
example {b : RAM.Numerical.Board 4 3 (Fin 4) (Fin 3)} {y : RAMLib.Online.Flat.Exit 25}
    (h : RAM.Numerical.Board.Live 111 40 y b) :
    ∃ z : RAMLib.Online.Flat.Exit 25,
      ExecWithin (M := real) 40 (RAM.Numerical.Board.prepare 4 3 3 111) y.2 z.2 485 ∧
      z.1 = y.1 ∧ RAM.Numerical.Board.Ready 111 40 z b :=
  h.prepare (by decide) (by decide)

/-- The first job adds 300 instructions, including the initialization
of the occupation vector. Its 27 input cells end before the random pool. -/
example {b : RAM.Numerical.Board 4 3 (Fin 4) (Fin 3)} {y : RAMLib.Online.Flat.Exit 25} {w : ℕ}
    (h : RAM.Numerical.Board.Ready 111 w y b) (wide : RAM.ticketWidth 4 ≤ w)
    (fit : RAM.Numerical.Board.reserve 4 3 3 111 < 2^w) :
    ∃ z : RAMLib.Online.Flat.Exit 25,
      ExecWithin (M := real) w (RAM.Numerical.Board.submit 4 3 3 111) y.2 z.2 300 ∧
      z.1 = y.1 ∧ RAM.Numerical.Board.Loaded 111 w z b :=
  h.submit wide fit

example : GraphAlgorithms.Elim.Incidence.Machine.Stream.frontSize 4 3 = 27 := by decide

/-- The rate solves on the four-vertex path share one failure allowance. -/
example : (RAM.RateLoop.rounds 4 + 1 : ℝ) * (4 / (RAM.Numerical.Board.tickets 4 : ℝ)) ≤
    1/1024 := by
  apply (RAM.Numerical.Board.rate_risk_le (by decide : 2 ≤ 4)).trans
  norm_num

example {w : ℕ} (wide : 2^1 < 2^w) :
    RAM.Numerical.Board.rateTime (RAMLib.Online.Source.coin w wide) 4 3 ≤ 7*3^105 :=
  RAM.Numerical.Board.rateTime_le wide (by decide) (by decide)

/-- The unsigned incidence pass uses both endpoints and preserves all
four input arrays. The last cell of the output is address 15. -/
example {s : D} {x : Vec 4} (rows : Kernel.Indices s 0 path.src)
    (cols : Kernel.Indices s 3 path.dst) (wt : Holds s 6 path.weight) (vec : Holds s 9 x) :
    ∃ t, Exec (M := real) 5 (GraphAlgorithms.Edges.weightedAt .plus 3 0 3 6 9 13) s t 61 ∧
      Holds t 13 (fun e => path.weight e * (x (path.src e) + x (path.dst e))) ∧
      Kernel.Outside s t 13 3 :=
  GraphAlgorithms.Edges.weightedAt_spec (G := path) .plus rows cols wt vec
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Including the walk supply and probes adds two more units of
inverse-fifth-power risk to the allowance for rate solves. -/
example : RAM.Numerical.Board.turnRisk 4 ≤ 3/1024 := by
  apply (RAM.Numerical.Board.turnRisk_le (by decide : 2 ≤ 4)).trans
  norm_num

example {w : ℕ} (wide : 2^1 < 2^w) :
    RAM.Numerical.Board.generateTime (RAMLib.Online.Source.coin w wide) 4 3 ≤ 7*3^107 :=
  RAM.Numerical.Board.generateTime_le wide (by decide) (by decide)

/-- The centered step on the path has energy and squared norm both equal
to four. The stopping comparison includes this boundary. -/
example : Power.Good path ![1,1,-1,-1] := by
  norm_num [Power.Good,GraphAlgorithms.Graph.energy_eq,dotProduct,path,Fin.sum_univ_succ]

example : ¬ Power.Good path 0 := by simp [Power.Good,dotProduct]

example {w : ℕ} (wide : 2^1 < 2^w) :
    RAM.Numerical.Board.firstWalkTime (RAMLib.Online.Source.coin w wide) 4 3 ≤ 7*3^121 :=
  RAM.Numerical.Board.firstWalkTime_le wide (by decide) (by decide)

/-- The branch allowance covers a full turn with three levels, including
the lookup of the live test count and the copy of the revised weights. -/
example {w : ℕ} (wide : 2^1 < 2^w) :
    RAM.Numerical.Board.turnTime (RAMLib.Online.Source.coin w wide) 4 3 3 ≤ 7*3^127 :=
  RAM.Numerical.Board.turnTime_le wide (by decide) (by decide) (by decide)

example : (RAM.Numerical.Board.threshold 4 : ℝ) = RealCut.factor (List.finRange 4) :=
  RAM.Numerical.Board.threshold_eq 4

end UniformCut.Checks
