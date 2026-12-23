import Algorithms.Graph.FairFlow.ApproximatorRun

/-! Embed the online approximator between two deterministic blocks.
The prefix supplies the graph at zero and can save data above the
builder's workspace. The suffix receives the actual refined rows and
the saved data in the same memory. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms RAMLib RAMLib.Registers RAMLib.Online RAMLib.Online.Flat Cslib
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
    (G : Network V E) {w U T : ℕ} {xs : Cells} {a : D}
local notation "N" => Fintype.card V
local notation "M" => Fintype.card E
local notation "enumV" => Fintype.equivFin V
local notation "B" => G.autoBits
local notation "Q" => G.tableStart
local notation "R" => approximatorRate (B)

def reserved := max G.approximatorLimit (3 + G.tableStart + signCount B N)

def throughHierarchy (pre : MatrixAlgorithms.Block) (post : CPU 25) :=
  sampleAfter (.seq pre prepareSigns) (.seq (finishUsing G.approximatorCode) post)

theorem throughHierarchy_spec {wide : 2^1 < 2^w} {pre : MatrixAlgorithms.Block}
    (run : GenericRAM.ExecWithin w pre (MatrixAlgorithms.initial xs) a U)
    (zero : a.regs 0 = .inl 0) (cells : GenericRAM.OutputsSlice a.mem 0 G.rawCells)
    (post : CPU 25) (out : Fin 25) (result : Exit 25 → Prop)
    (width : inputWidth B N M ≤ w) (room : G.approximatorLimit < 2^w)
    (fit : (G.throughHierarchy pre post).size < 2^w)
    (finish : ∀ z : Data 25, G.ApproxOutput (z.regs 6,z) →
      (∀ j, G.reserved ≤ j → z.mem j = a.mem j) →
      ∃ u, GenericRAM.ExecWithin w post z u T ∧
        GenericRAM.Algebraic.real.validMove w (u.regs out) = true ∧ result (u.regs out,u)) :
    let src := signSource w wide
    let prog := (G.throughHierarchy pre post).program out
    let x := (0,start25 xs)
    let time := U+G.approximatorTime+T
    let z := Online.run (step src prog) time x
    Workspace src prog x time (time+9) ∧ OracleComp.QueriesSatisfy (· = 1) z ∧
    (Meter.record z 0).expectReal (fun a => (a.2:ℝ)) ≤ signCount B N ∧
    z.expectReal (fun a => a.result.elim 1 (fun y => Random.miss (result y))) ≤ 1/2^B := by
  let src := signSource w wide
  let F := finishCost N (Fintype.card ↥(live G.cap)) B R
  let setup := 71*M+4*B+117
  let count := signCount B N
  obtain ⟨_,_,d,init,ready,data⟩ := G.prepare_from src a zero cells width
  have eq : U+G.approximatorTime+T = Buffer.deadline src (U+setup) count (F+T) := by
    change U+(setup+(15*count+3)+F)+T = U+setup+(15*count+2+(F+T+1))
    omega
  dsimp only
  rw [eq]
  apply fromPrepared (xs := xs) (H := R) (run.seq init) ready data
    (.seq (finishUsing G.approximatorCode) post) out result fit
  intro z y ok state
  obtain ⟨u,go,base,tape,h⟩ := ok.approximatorUsing state (G.approximator_rows room)
    forest_limit room
  have keep (j) (hj : G.reserved ≤ j) : u.mem j = a.mem j := by
    unfold reserved at hj
    have old := ok.2.2.1 j (by omega)
    rw [← state] at old
    exact (h.keep j (by omega) (.inr (by omega))).trans old
  obtain ⟨v,last,valid,res⟩ := finish u (h.output base) keep
  exact ⟨v,go.seq last,valid,res⟩

end GraphAlgorithms.Congestion.Network
