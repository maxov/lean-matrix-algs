import Algorithms.Graph.FairFlow.Raw
import Algorithms.Machine.Randomness.Online.Pipeline
import Algorithms.Machine.Randomness.Online.View

/-! A single online program from raw graph cells through a deterministic
postprocessing block. The block sees the sampler's exact exit state
with one extra register. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms RAMLib RAMLib.Registers RAMLib.Online RAMLib.Online.Flat Cslib
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
    {G : Network V E} {w H R T endAt : ℕ}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
local notation "B" => G.autoBits
local notation "Q" => G.tableStart

def sampleAfter (setup : MatrixAlgorithms.Block) (body : CPU 25) :=
  Buffer.pipeline (rename (localReg 1) setup) (signSlots.trans (localReg 1)) body

def withSigns (body : CPU 25) := sampleAfter prepareSigns body

def start25 (xs : Cells) : Data 25 :=
  (GenericRAM.State.initList (M := GenericRAM.Algebraic.real) (.inl 0) xs).data

def signSource (w : ℕ) (wide : 2^1 < 2^w) : Source := ⟨.word,w,1,wide⟩

/-- The prefix can include the caller's deterministic computation.
The preserved memory is the one just before sign preparation. -/
theorem fromPrepared {wide : 2^1 < 2^w} {xs : Cells} {pre : MatrixAlgorithms.Block}
    {d : D} {U : ℕ} {before : ℕ → ℕ ⊕ ℝ}
    (run : GenericRAM.ExecWithin w pre (MatrixAlgorithms.initial xs) d U)
    (ready : Buffer.Input (signSource w wide) signSlots Q (signCount B N) d)
    (data : G.Prepared d before) (body : CPU 25) (out : Fin 25)
    (result : Exit 25 → Prop) (fit : (sampleAfter pre body).size < 2^w)
    (post : ∀ (z : Data 25) y, G.RawOutput enumV H y before → view (localReg 1) z = y.2 →
      ∃ u, GenericRAM.ExecWithin w body z u T ∧
        GenericRAM.Algebraic.real.validMove w (u.regs out) = true ∧ result (u.regs out,u)) :
    let src := signSource w wide
    let prog := (sampleAfter pre body).program out
    let x := (0,start25 xs)
    let time := Buffer.deadline src U (signCount B N) T
    let z := Online.run (step src prog) time x
    Workspace src prog x time (time+9) ∧ OracleComp.QueriesSatisfy (· = 1) z ∧
    (Meter.record z 0).expectReal (fun a => (a.2:ℝ)) ≤ signCount B N ∧
    z.expectReal (fun a => a.result.elim 1 (fun y => Random.miss (result y))) ≤ 1/2^B := by
  let total := signCount B N
  obtain ⟨u,go,eq,_⟩ := invokeWithin (x := start25 xs) (Nat.le_add_right 24 1) run
  change view (localReg 1) u = d at eq
  subst d
  refine Buffer.pipeline_coins (T := T) (d := body) (signLayout B enumV) go
    ready.lift fit out (G.Certificate H) result (G.sampled_certificate H) ?_
  intro t z hz ok
  apply post z (.inl total,view (localReg 1) z) _ rfl
  exact data.output (wide := wide) enumV _ _ ⟨rfl,by simpa [signSource] using hz.restrict⟩ ok

theorem fromRaw {wide : 2^1 < 2^w} (body : CPU 25) (out : Fin 25)
    (result : Exit 25 → Prop) (width : inputWidth B N (Fintype.card E) ≤ w)
    (fit : (withSigns body).size < 2^w)
    (post : ∀ (z : Data 25) y, G.RawOutput enumV H y → view (localReg 1) z = y.2 →
      ∃ u, GenericRAM.ExecWithin w body z u T ∧
        GenericRAM.Algebraic.real.validMove w (u.regs out) = true ∧ result (u.regs out,u)) :
    let src := signSource w wide
    let prog := (withSigns body).program out
    let x := (0,start25 G.rawCells)
    let time := inputTime B N (Fintype.card E)+T
    let z := Online.run (step src prog) time x
    GenericRAM.Algebraic.InputFits w G.rawCells ∧
    Workspace src prog x time (time+9) ∧ OracleComp.QueriesSatisfy (· = 1) z ∧
    (Meter.record z 0).expectReal (fun a => (a.2:ℝ)) ≤ signCount B N ∧
    z.expectReal (fun a => a.result.elim 1 (fun y => Random.miss (result y))) ≤ 1/2^B := by
  let src := signSource w wide
  let total := signCount B N
  let setup := 71*Fintype.card E+4*B+117
  obtain ⟨fits,_,d,run,ready,data⟩ := G.prepare_input src width
  have time : inputTime B N (Fintype.card E)+T = Buffer.deadline src setup total T := by
    change setup+(15*total+3)+T = setup+(15*total+2+(T+1))
    omega
  dsimp only
  rw [time]
  exact ⟨fits,fromPrepared (xs := G.rawCells) run ready data body out result fit post⟩

end GraphAlgorithms.Congestion.Network
