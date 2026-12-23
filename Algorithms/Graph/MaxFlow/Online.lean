import Algorithms.Graph.MaxFlow.Request
import Algorithms.Graph.FairFlow.ApproximatorShape

/-! A single online execution. The RAM computes the solver controls
above the hierarchy workspace. The same sampled execution supplies the compact
graph with restoration indices and the refined rows to the continuation. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow
open MatrixAlgorithms RAMLib RAMLib.Registers RAMLib.Online RAMLib.Online.Flat Cslib
open RAMLib.Algebraic
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Network V E} {w r H : ℕ} {xs : Cells} {u v : V} {ε : ℝ}
local notation "N" => Fintype.card V
local notation "A" => Fintype.card (Subtype (· ∈ live G.cap))
local notation "B" => G.autoBits
local notation "EdgesN" => Fintype.card E
local notation "P" => COO.height (Fintype.card E)-1
local notation "R" => approximatorRate (B)

def prefixCode (n m k b r : ℕ) : CPU 88 :=
  .seq (Setup.prepare n m k b r)
    (.seq (.op (.const 0 (.word 0))) (rename (localReg 64) prepareSigns))

def prefixTime (n b Y : ℕ) := 2254+4*Order.orderDepth ((b+1)*n*2)+4*Y.log2

def builderRegs := Registers.initial (by decide : 25 ≤ 88)

variable (G) in
def pipeline (r : ℕ) (tail : CPU 88) :=
  Buffer.pipeline (prefixCode N EdgesN A B r) (signSlots.trans (localReg 64))
    (.seq (rename builderRegs (finishUsing G.approximatorCode)) tail)

def start (xs : Cells) : Data 88 :=
  (GenericRAM.State.initList (M := GenericRAM.Algebraic.real) (.inl 0) xs).data

theorem prefix_spec {wide : 2^1 < 2^w} (width : inputWidth B N EdgesN ≤ w)
    (sep : COO.width EdgesN+67 ≤ r)
    (room : r+MatrixAlgorithms.Workspace.Segment.space (LevelOrder.pitch N A (B+1)) ≤ 2^w)
    (ep : 0 < ε) :
    GenericRAM.Algebraic.InputFits w (encoded G u v ε) ∧
      ∃ (z : Data 88) (before : ℕ → ℕ ⊕ ℝ),
      GenericRAM.ExecWithin w (prefixCode N EdgesN A B r) (start (encoded G u v ε)) z
        (prefixTime N B (Setup.inverse ε)+(71*EdgesN+4*B+117)) ∧
      Buffer.Input (signSource w wide) (signSlots.trans (localReg 64))
        G.tableStart (signCount B N) z ∧
      G.Prepared (view (localReg 64) z) before ∧
        GenericRAM.OutputsSlice before r (controls G u v ε) := by
  let x := start (encoded G u v ε)
  have initial : GenericRAM.OutputsSlice x.mem 0 (encoded G u v ε) := initial_slice _
  obtain ⟨t,config,raw,out,valid⟩ := Setup.prepare_spec (s := x) ep initial
    (by omega) (by omega) room
  let d := t.set 0 (.inl 0)
  have zero := exec_word (s := t) (dst := 0) (Nat.two_pow_pos w)
  obtain ⟨fits,_,e,prep,ready,data⟩ := G.prepare_from (signSource w wide) (view (localReg 64) d)
    rfl raw width
  obtain ⟨z,go,eq,_⟩ := invokeWithin (x := d) (Nat.le_add_right 24 64) prep
  change view (localReg 64) z = e at eq
  subst e
  refine ⟨⟨?_,?_⟩,z,d.mem,(config.seq (zero.within.seq go)).mono ?_,ready.lift,data,out⟩
  · rw [encoded,List.length_append,rawCells_length,query_length]
    omega
  · intro a ha
    exact (List.mem_append.mp ha).elim (fits.2 a) (valid a)
  simp only [prefixTime,Setup.configTime,Setup.inverse,Nat.log2_eq_log_two,
    Nat.log_pow Nat.one_lt_two]
  omega

theorem build_spec {z : Data 88} {y : Exit 24} {before : ℕ → ℕ ⊕ ℝ}
    (raw : G.RawOutput (Fintype.equivFin V) R y before)
    (state : view (localReg 64) z = y.2)
    (room : G.approximatorLimit < 2^w) (keep : G.reserved ≤ r)
    (input : GenericRAM.OutputsSlice before r xs) :
    ∃ t, GenericRAM.ExecWithin w (rename builderRegs (finishUsing G.approximatorCode)) z t
        (finishCost N A B R) ∧
      (∀ j : Fin 88, 25 ≤ j.val → t.regs j = z.regs j) ∧
      GenericRAM.OutputsSlice t.mem r xs ∧
      GenericRAM.OutputsSlice t.mem ((P)+2) (compactData G) ∧
      ∃ ps : List (V → V), ps.length = B+1 ∧
        G.Approximates ps (qualityBound B (confidence B B)) ∧
        GenericRAM.OutputsSlice t.mem G.hierarchyBase (ps.flatMap (Refinement.row (Fintype.equivFin V))) := by
  obtain ⟨d,go,_,tape,out⟩ := raw.approximatorUsing (s := view builderRegs z)
    state (G.approximator_rows room) forest_limit room
  have high := raw.2.2.1
  have cells := raw.2.1
  rw [← state] at high cells
  rw [compact_length.1,GenericRAM.outputsSlice_cons,GenericRAM.outputsSlice_cons] at cells
  refine ⟨_,Registers.within builderRegs go,?_,Record.keepSlice input ?_,
    Record.keepSlice cells.2.2 ?_,G.refined tape,G.refined_length tape,out.quality.2.1,out.rows⟩
  · intro j hj
    apply Registers.other
    intro i eq
    have : i.val = j.val := congrArg Fin.val eq
    omega
  · intro j lo _
    unfold reserved at keep
    exact (out.keep j (by omega) (.inr (by omega))).trans (high j (by omega))
  intro j lo hi
  rw [compact_length.2,compact_end] at hi
  exact out.keep j (by unfold COO.height COO.weights COO.columns at lo; omega) (.inl (by omega))

theorem pipeline_spec {wide : 2^1 < 2^w} (tail : CPU 88) (result : Exit 88 → Prop)
    (width : inputWidth B N EdgesN ≤ w) (sep : COO.width EdgesN+67 ≤ r) (top : r+67 < 2^w)
    (space : r+MatrixAlgorithms.Workspace.Segment.space (LevelOrder.pitch N A (B+1)) ≤ 2^w)
    (ep : 0 < ε) (keep : G.reserved ≤ r)
    (fit : (pipeline G r tail).size < 2^w)
    (resume : ∀ (t : Data 88) (ps : List (V → V)), ps.length = B+1 →
      G.Approximates ps (qualityBound B (confidence B B)) →
      GenericRAM.OutputsSlice t.mem r (controls G u v ε) →
      GenericRAM.OutputsSlice t.mem ((P)+2) (compactData G) →
      GenericRAM.OutputsSlice t.mem G.hierarchyBase (ps.flatMap (Refinement.row (Fintype.equivFin V))) →
      ∃ u, GenericRAM.ExecWithin w tail t u H ∧
        GenericRAM.Algebraic.real.validMove w (u.regs 4) = true ∧ result (u.regs 4,u)) :
    let src := signSource w wide
    let prog := (pipeline G r tail).program 4
    let x := (0,start (encoded G u v ε))
    let time := prefixTime N B (Setup.inverse ε)+G.approximatorTime+H
    let z := Online.run (step src prog) time x
    GenericRAM.Algebraic.InputFits w (encoded G u v ε) ∧
    Online.Workspace src prog x time (time+9) ∧ OracleComp.QueriesSatisfy (· = 1) z ∧
    (Meter.record z 0).expectReal (fun a => (a.2:ℝ)) ≤ signCount B N ∧
    z.expectReal (fun a => a.result.elim 1 (fun y => Random.miss (result y))) ≤ 1/2^B := by
  let src := signSource w wide
  let F := finishCost N A B R
  let U := 71*EdgesN+4*B+117
  let count := signCount B N
  have room := G.limit_le_reserved.trans (keep.trans (Nat.le_add_right _ 67))
  obtain ⟨input,d,before,run,ready,data,saved⟩ :=
    prefix_spec (G := G) (wide := wide) (u := u) (v := v) width sep space ep
  let fee := prefixTime N B (Setup.inverse ε)
  have eq : fee+G.approximatorTime+H = Buffer.deadline src (fee+U) count (F+H) := by
    change fee+(U+(15*count+3)+F)+H = fee+U+(15*count+2+(F+H+1))
    omega
  dsimp only
  rw [eq]
  refine ⟨input,Buffer.pipeline_coins (T := F+H)
    (d := .seq (rename builderRegs (finishUsing G.approximatorCode)) tail)
    (signLayout B (Fintype.equivFin V)) run ready fit 4 (G.Certificate R) result
    (G.sampled_certificate R) ?_⟩
  intro t z hz ok
  have raw := data.output (wide := wide) (Fintype.equivFin V) _
    (.inl count,view (localReg 64) z) ⟨rfl,by simpa [signSource] using hz.restrict⟩ ok
  obtain ⟨e,go,_,req,compact,ps,size,good,rows⟩ :=
    build_spec (z := z) raw rfl (room.trans_lt top) keep saved
  obtain ⟨u,last,valid,answer⟩ := resume e ps size good req compact rows
  exact ⟨_,go.seq last,valid,answer⟩

end GraphAlgorithms.Congestion.Network.MaxFlow
