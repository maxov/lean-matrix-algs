import Algorithms.Graph.FairFlow.CutScan
import Algorithms.Graph.Congestion.StartLevel

/-! Arrange two equal-size tables side by side. Reuse the refinement
scratch range for the output, identity indices and group sums. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Algebraic RAMLib.Sequence Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Network V E}
    {w r c j a p z : ℕ} {s t : D} {q : Buckets V (E ⊕ E)} {P : V → V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V

def openCuts : Block :=
  .seq (.op (.copy 17 6)) <| .seq (.op (.copy 18 7)) <| .seq (.op (.copy 19 7)) <|
  .seq (.op (.alu .wordSub 4 ![7,6])) <| .seq (.op (.alu .wordAdd 4 ![7,4]))
    (.op (.alu .wordAdd 15 ![4,2]))

theorem openCuts_spec {n k : ℕ} (h : Refinement.Head n (r+k) w 0 r s)
    (room : r+k+k+n < 2^w) :
    ∃ t, Exec w openCuts s t 6 ∧ t.regs 17 = .inl r ∧ t.regs 18 = .inl (r+k) ∧
      t.regs 19 = .inl (r+k) ∧ t.regs 4 = .inl (r+k+k) ∧ t.regs 15 = .inl (r+k+k+n) ∧
      t.mem = s.mem := by
  unfold openCuts
  refine ⟨_,thenDo 5 (exec_copy h.here (by omega)) <|
    thenDo 4 (exec_copy (n := r+k) (by exact h.table) (by omega)) <|
    thenDo 3 (exec_copy (n := r+k) (by exact h.table) (by omega)) <|
    thenDo 2 (exec_wordSub (i := r+k) (j := r) (by exact h.table) (by exact h.here)
      (by omega) (by omega)) <|
    thenDo 1 (exec_wordAdd (u := r+k) (v := k) (by exact h.table)
      (by exact congrArg Sum.inl (by omega : r+k-r = k)) (by omega))
      (exec_wordAdd (u := r+k+k) (v := n) rfl (by exact h.len) (by omega)),
    rfl,rfl,rfl,?_,?_,rfl⟩
  all_goals simp [Data.set]

def startCuts : Block := .seq openCuts Levels.identity

omit [Fintype E] in
theorem WeightInput.startCuts {k : ℕ} (h : WeightInput G enumV q a p w s)
    (head : Refinement.Head N (r+k) w 0 r s) (sep : p+N ≤ r) (room : r+k+k+N < 2^w) :
    ∃ t, ExecWithin w Traversal.startCuts s t (N*6+9) ∧ CutInput G q w a p (r+k+k) t ∧
      t.regs 17 = .inl r ∧ t.regs 18 = .inl (r+k) ∧ t.regs 19 = .inl (r+k) ∧
      Kernel.Outside s t (r+k+k) N := by
  obtain ⟨d,go,src,dst,stop,tmp,next,mem⟩ := openCuts_spec head room
  have k0 := Frame.saved go.within
  obtain ⟨t,init,out,keep,fr⟩ := Levels.identity_spec
    ⟨(k0 1 (by decide)).trans head.one,(k0 2 (by decide)).trans head.len⟩
    tmp (by omega : N < 2^w) room.le
  have safe : Kernel.Outside s t (r+k+k) N := fun i hi => (fr i hi).trans (congrFun mem i)
  rw [← root_keys] at out
  exact ⟨t,(go.within.seq init).mono (by omega),
    ⟨h.keep (fun i hi => safe i (by omega)),
      ⟨(keep 1 (by decide)).trans ((k0 1 (by decide)).trans head.one),
        (keep 2 (by decide)).trans ((k0 2 (by decide)).trans head.len)⟩,
      (keep 0 (by decide)).trans ((k0 0 (by decide)).trans head.zero),
      (keep 15 (by decide)).trans next,out⟩,
    (keep 17 (by decide)).trans src,(keep 18 (by decide)).trans dst,
    (keep 19 (by decide)).trans stop,safe⟩

end GraphAlgorithms.Congestion.Network.Traversal
