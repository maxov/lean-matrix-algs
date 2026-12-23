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

omit [DecidableEq V] [DecidableEq E] in
theorem limit_le_reserved : G.approximatorLimit ≤ G.reserved := le_max_left ..

variable {G} in
/-- Resume from the sampled signs. Both the inline program and the program
that branches on the scale keep the caller's data above the same limit. -/
theorem RawOutput.build {before : ℕ → ℕ ⊕ ℝ} {y : Exit 24} {z : Data 25}
    (raw : G.RawOutput enumV R y before) (state : view (localReg 1) z = y.2)
    (room : G.approximatorLimit < 2^w) :
    ∃ u, GenericRAM.ExecWithin w (finishUsing G.approximatorCode) z u
        (finishCost N (Fintype.card ↥(live G.cap)) B R) ∧
      G.ApproxOutput (u.regs 6,u) ∧ ∀ j, G.reserved ≤ j → u.mem j = before j := by
  obtain ⟨u,go,base,tape,out⟩ := raw.approximatorUsing state (G.approximator_rows room)
    forest_limit room
  refine ⟨_,go,out.output base,?_⟩
  intro j hj
  unfold reserved at hj
  have old := raw.2.2.1 j (by omega)
  rw [← state] at old
  exact (out.keep j (by omega) (.inr (by omega))).trans old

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
  obtain ⟨u,go,rows,keep⟩ := ok.build state room
  obtain ⟨v,last,valid,res⟩ := finish u rows keep
  exact ⟨v,go.seq last,valid,res⟩

end GraphAlgorithms.Congestion.Network
