import Algorithms.Graph.FairFlow.ResumeTrim
import Algorithms.Matrix.Core.Copy

/-! Return the cut in the retired projection column. Keep the
stride and arc count available for reading the flow page. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {a n k p q j z r w h d b : ℕ} {s : D}
variable {V : Type} [Fintype V] [DecidableEq V] {A U W : Finset V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
open Workspace

def prepareCopy : Block :=
  .seq (.op (.copy 4 3)) (.seq (.op (.copy 23 20)) (.op (.const 0 (.word 0))))

def resumeMatch : Block :=
  .seq readResume <| .seq (Segment.locate 19 6 5 10 17) <|
  .seq prepareCopy (Kernel.copy 5)

theorem resumeMatch_spec (one : s.regs 1 = .inl 1) (ptr : s.regs 19 = .inl (p+3))
    (stride : s.regs 6 = .inl a) (count : s.regs 20 = .inl k)
    (data : OutputsSlice s.mem p (resumeCells z A.card d))
    (cut : OutputsSlice s.mem (Segment.page (p+3) a 17) (flags A W))
    (low : d+A.card ≤ z) (hi : z ≤ p) (len : A.card ≤ a) (small : k ≤ a)
    (room : p+3+Segment.space a ≤ 2^w) :
    ∃ t, ExecWithin w resumeMatch s t (A.card*7+19) ∧
      t.regs 0 = .inl 0 ∧ t.regs 1 = .inl 1 ∧ t.regs 22 = .inl z ∧
      t.regs 6 = .inl a ∧ t.regs 23 = .inl k ∧
      OutputsSlice t.mem d (flags A W) ∧ Outside s t d A.card := by
  obtain ⟨le,fit⟩ := Segment.page_bounds (p+3) a 17
  obtain ⟨u,go,mem,dst,len',addr⟩ := readResume_spec (w := w) one ptr data low hi (by omega)
  have reg := Frame.saved go.within
  obtain ⟨v,page,out,fr⟩ := Segment.locate_spec (dst := 5) (tmp := 10) 17
    ((reg 19 rfl).trans ptr) ((reg 6 rfl).trans stride) (by decide) room
  let y := ((v.set 4 (.inl d)).set 23 (.inl k)).set 0 (.inl 0)
  have init : Exec w prepareCopy v y 3 := by
    unfold prepareCopy
    exact thenDo 2 (exec_copy ((fr.reg 3 (by decide)).trans addr) (by omega)) <|
      thenDo 1 (exec_copy (n := k) (by exact (fr.reg 20 (by decide)).trans ((reg 20 rfl).trans count))
        (by omega)) (exec_word (n := 0) (by omega))
  have unit := (fr.reg 1 (by decide)).trans ((reg 1 rfl).trans one)
  have eq : y.mem = s.mem := fr.mem_eq.trans mem
  obtain ⟨t,run,result,keep,safe⟩ := copySlice (s := y) (n := A.card) (p := d) (src := 5)
    (q := Segment.page (p+3) a 17) ⟨unit,(fr.reg 2 (by decide)).trans len'⟩ rfl out
    (by decide) (by omega : A.card < 2^w) (by omega) (by omega) (.inr (by omega))
    (l := flags A W) (column_length A _) (by rw [eq]; exact cut) (by simp [flags,column_eq,admissible])
  unfold resumeMatch
  refine ⟨t,?_,keep 0 (by decide),(keep 1 (by decide)).trans unit,
    (keep 22 (by decide)).trans ((fr.reg 22 (by decide)).trans dst),
    (keep 6 (by decide)).trans ((fr.reg 6 (by decide)).trans ((reg 6 rfl).trans stride)),
    keep 23 (by decide),result,fun i hi => (safe i hi).trans (congrFun eq _)⟩
  exact (go.seq (page.seq (init.seq run))).within.mono (by omega)

end GraphAlgorithms.Congestion.Network.Regional
