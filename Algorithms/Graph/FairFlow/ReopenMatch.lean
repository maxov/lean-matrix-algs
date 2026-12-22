import Algorithms.Graph.FairFlow.GenerateArcs
import Algorithms.Graph.FairFlow.MatchArguments
import Algorithms.Graph.FairFlow.ResumeTrim
import Algorithms.Graph.FairFlow.FlowColumns

/-! Regenerate only the ordinary arc keys below the flow page. Keep
the solver stride and read back the cut and side pointers. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Network V E}
    {w p q a n m k j z h b o : ℕ} {s : D} {A : Finset V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
local notation "ord" => Equiv.symm (Fintype.equivFin E)
local notation "pool" => Incidences.limit a N (Fintype.card E)
local notation "count" => List.length (ordinaryKeys G A)
local notation "pairs" => List.flatMap (recordCells A) (ordinary G A)

def reopenMatch (p : ℕ) : Block :=
  .seq (openMatch p) <| .seq (.op (.copy 18 6)) <| .seq generateOrdinary readResume

theorem ProposalStart.reopen (start : ProposalStart s a pool A.card N j z h b)
    (weights : IndexedWeights G ord a w s)
    (parent : OutputsSlice s.mem j (Network.vertices enumV A))
    (stride : s.regs 6 = .inl m) (fit : m < 2^w) (depth : b+1 < 2^w)
    (gap : pool+N ≤ j) (lo : j+A.card ≤ h) (low : h+A.card ≤ z)
    (hi : z+A.card ≤ p) (room : p+3+3*count < 2^w) :
    ∃ t, ExecWithin w (reopenMatch p) s t (G.regionSize A*22+A.card*16+46) ∧
      t.regs 0 = .inl 0 ∧ t.regs 1 = .inl 1 ∧ t.regs 3 = .inl h ∧
      t.regs 4 = .inl (p+3+3*count) ∧ t.regs 12 = .inl N ∧ t.regs 18 = .inl m ∧
      t.regs 19 = .inl (p+3) ∧ t.regs 21 = .inl A.card ∧ t.regs 22 = .inl z ∧
      OutputsSlice t.mem (p+3) pairs ∧ Outside s t p (3+3*count) := by
  have len := ordinary_length (G := G) (A := A)
  obtain ⟨u,openGo,input,num,_,_,_,head,fr⟩ := start.openMatch_spec weights.addr gap lo low hi depth
    (by omega : p+3 < 2^w)
  have save := exec_copy (dst := 18) ((Frame.saved openGo.within 6 rfl).trans stride) fit
  let d := u.set 18 (.inl m)
  have ready : ArcInput d pool a j (p+3) N A.card :=
    ⟨input.nil,input.one,input.parent,input.base,input.dir,input.size,input.keys,input.dest⟩
  have data : OutputsSlice d.mem j (Network.vertices enumV A) := by
    apply Algebraic.Record.keepSlice parent
    intro i _ g
    rw [vertices_length] at g
    exact fr i (by omega)
  obtain ⟨v,run,endAt,n,arcs,safe⟩ := ready.generateOrdinary
    (weights.keep (fun i hi => fr i (by omega))) num data (by omega) gap (by omega)
    (by rw [len]; omega : p+3+(pairs).length < 2^w)
  rw [len] at endAt safe
  have keep := Frame.saved run
  have one := (keep 1 rfl).trans ready.one
  have base := (keep 19 rfl).trans ready.dest
  have header : OutputsSlice v.mem p (resumeCells z A.card h) := by
    apply Algebraic.Record.keepSlice head
    intro i _ g
    change i < p+3 at g
    exact safe i (.inl g)
  obtain ⟨t,read,mem,side,_,cut⟩ := readResume_spec one base header low (by omega)
    (by omega : p+3 < 2^w)
  have last := Frame.saved read.within
  refine ⟨t,(openGo.within.seq (save.within.seq (run.seq read.within))).mono (by omega),
    (last 0 rfl).trans ((keep 0 rfl).trans ready.nil),(last 1 rfl).trans one,cut,
    (last 4 rfl).trans endAt,(last 12 rfl).trans ((keep 12 rfl).trans ready.size),
    (last 18 rfl).trans ((keep 18 rfl).trans (by rfl)),(last 19 rfl).trans base,
    (last 21 rfl).trans n,side,by rwa [mem],?_⟩
  intro i hi
  rw [mem,safe i (by omega)]
  exact fr i (by omega)

end GraphAlgorithms.Congestion.Network.Regional
