import Algorithms.Graph.MaxFlow.Accelerated.Solver

/-! The entire deterministic continuation, from a sampled sign table
through the success bit, cut mask and full edge array in original units. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Accelerated
open MatrixAlgorithms MatrixAlgorithms.Workspace RAMLib RAMLib.Algebraic RAMLib.Registers
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Network V E} {s t : V} {w : ℕ} {x : Machine} {ε : ℝ}
local notation "N" => Fintype.card V
local notation "A" => Fintype.card (Subtype (· ∈ live G.cap))
local notation "B" => G.autoBits
local notation "M" => Fintype.card E

variable (G) in
def baseAddr :=
  max (saveBase G) (Expanded.limit (pitch N A B) A N M)

variable (G) in
def top := endAt (baseAddr G) N A (B+1)+64

def solve (builder : Code real 25) (n m k b p q : ℕ) : Workspace.Program :=
  let addr := endAt p n k (b+1)
  .seq (rename builderRegs (finishUsing builder)) <|
    .seq (configure n m k b p addr) <|
    .seq (stage n k (b+1) (COO.height m-1+2) q p) <|
    .seq (loadPages p n k (b+1) (pitch n k b)) (finish n k b addr)

def solveTime (n m k b : ℕ) (ε : ℝ) :=
  finishCost n k b (approximatorRate b) +
    (configCost ε + (stageTime n k (b+1) +
      (pageTime n k (b+1) + finishTime n m k b (Setup.inverse ε))))

variable (G) in
def continuation :=
  solve G.approximatorCode N M A B (baseAddr G) G.hierarchyBase

theorem solve_spec {before : ℕ → ℕ ⊕ ℝ} {y : Online.Flat.Exit 24}
    (ne : s ≠ t) (pos : 0 < ε) (hi : ε ≤ 1)
    (raw : G.RawOutput (Fintype.equivFin V) (approximatorRate B) y before)
    (state : view (localReg 64) x = y.2)
    (input : [x.regs 85,x.regs 86,x.regs 87] = query s t ε)
    (room : top G < 2^w) :
    ∃ z, ExecWithin w (continuation G) x z (solveTime N M A B ε) ∧
      real.validMove w (z.regs 4) = true ∧ Result G s t ε (z.regs 4,z) := by
  let p := baseAddr G
  let q := endAt p N A (B+1)
  have keep : G.reserved ≤ p := (le_max_left ..).trans (le_max_left ..)
  have low : G.hierarchyBase+(B+1)*N ≤ p :=
    ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))).trans (le_max_left ..)
  have upper : Expanded.limit (pitch N A B) A N M ≤ p := le_max_right ..
  have past : G.tableStart ≤ p := by unfold reserved at keep; omega
  have sep : p+67 ≤ q := by unfold q endAt ownerBase; omega
  change q+64 < 2^w at room
  have space : q < 2^w := by omega
  have fit := G.limit_le_reserved.trans keep
  have hm : M < 2^w := by unfold Expanded.limit at upper; omega
  obtain ⟨d,run,regs,_,compact,ps,len,ok,rows⟩ :=
    build_spec (z := x) (xs := []) raw state (by omega : G.approximatorLimit < 2^w)
      keep (by simp [OutputsSlice])
  obtain ⟨a,setup,args,bank,mem⟩ := configure_spec (x := d) (s := s) (t := t) pos len
    (by rw [regs 85 (by decide),regs 86 (by decide),regs 87 (by decide)]; exact input)
    upper sep room
  have data := Record.keepSlice (other := a.mem) compact (by
    intro j _ hj
    rw [compact_length.2,compact_end] at hj
    exact mem _ (hj.trans_le past))
  have table := Record.keepSlice (other := a.mem) rows (by
    intro j _ hj
    rw [Record.cells_length _ (Refinement.row_length _),len] at hj
    exact mem _ (hj.trans_le low))
  obtain ⟨r,copy,staged,fr⟩ := stage_spec len args data table past low hm space
  obtain ⟨e,read,pages,high⟩ := loadPages_spec len
    (sizes (G := G.solverGraph) (Fintype.card_pos_iff.mpr ⟨s⟩) len).1 staged upper space
  obtain ⟨z,last,answer⟩ := finish_spec ne pos hi len ok pages
    (Record.keepSlice bank (fun j lo _ => (high j (by omega)).trans (fr j lo)))
    (by omega) room
  exact ⟨_,run.seq (setup.seq (copy.seq (read.seq last))),answer⟩

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Accelerated
