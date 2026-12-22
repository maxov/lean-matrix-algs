import Algorithms.Graph.FairFlow.CutDegrees

/-! Charge the whole vertex set using the existing adjacency directory.
Sum by block and store the boundary capacity once at each member. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Algebraic RAMLib.Sequence Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Network V E}
    {w r c j a p z : ℕ} {s t : D} {q : Buckets V (E ⊕ E)} {P : V → V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V

def openSum : Block :=
  .seq (.op (.copy 7 17)) <| .seq (.op (.copy 6 15)) <|
  .seq (.op (.alu .wordAdd 4 ![15,2])) (.op (.copy 14 2))

def cutColumn : Block := .seq weightColumn <| .seq openSum Kernel.groupSum

theorem WeightInput.cutColumn (h : WeightInput G enumV q a p w s) (adj : G.Adjacency q)
    (zero : s.regs 0 = .inl 0) (head : Kernel.Bounds s N) (base : s.regs 16 = .inl (r+N+N))
    (cur : s.regs 14 = .inl j) (dst : s.regs 15 = .inl (j+N)) (ptr : s.regs 17 = .inl r)
    (out : s.regs 18 = .inl c) (sep : p+N ≤ r) (low : r+N ≤ c) (high : c+N ≤ j)
    (room : j+N+N+N < 2^w) (row : OutputsSlice s.mem r (Refinement.row enumV P))
    (src : OutputsSlice s.mem j (vertices enumV univ)) :
    ∃ t, ExecWithin w Traversal.cutColumn s t (29*G.regionSize univ+24*N+36) ∧
      OutputsSlice t.mem c (pruneBatch G P).caps ∧
      (∀ i, i < c ∨ c+N ≤ i → i < j+N ∨ j+N+N+N ≤ i → t.mem i = s.mem i) := by
  obtain ⟨u,go,fr,charges⟩ := h.column adj zero head.one base cur
    (by rw [card_univ]; exact head.len) dst sep (by omega) (by rw [card_univ])
    (by rw [card_univ]; omega) row src
  rw [card_univ] at fr
  rw [charges_full] at charges
  have k := Frame.saved go
  have wt := (k 15 (by decide)).trans dst
  have n := (k 2 (by decide)).trans head.len
  have setup : ∃ v, Exec w openSum u v 4 ∧ v.regs 7 = .inl r ∧ v.regs 6 = .inl (j+N) ∧
      v.regs 4 = .inl (j+N+N) ∧ v.regs 14 = .inl N ∧ v.mem = u.mem := by
    exact ⟨_,thenDo 3 (exec_copy ((k 17 (by decide)).trans ptr) (by omega)) <|
      thenDo 2 (exec_copy (n := j+N) (by exact wt) (by omega)) <|
      thenDo 1 (exec_wordAdd (u := j+N) (v := N) (by exact wt) (by exact n) (by omega))
        (exec_copy (n := N) (by exact n) (by omega)),rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨v,setup,keys,values,tmp,size,mem⟩ := setup
  have keep := Frame.saved (go.seq setup.within)
  obtain ⟨t,run,res,rest⟩ := Kernel.groupSum_spec (s := v) (index := labels enumV P)
    (values := degrees G P) ⟨(keep 1 (by rfl)).trans head.one,(keep 2 (by rfl)).trans head.len⟩
    keys values ((keep 18 (by rfl)).trans out) tmp size room low (by omega) le_rfl
    (fun i => (congrFun mem _).trans ((fr _ (by omega)).trans ((Refinement.row_at enumV).mp row i)))
    (fun i => (congrFun mem _).trans (Mark.holds_fields charges i))
  rw [block_totals] at res
  refine ⟨t,(go.seq (setup.seq run).within).mono (by omega),?_,
    fun i hi hu => (rest i hi (by omega)).trans ((congrFun mem _).trans (fr i (by omega)))⟩
  intro i hi
  simpa [Mark.Batch.caps,Mark.fields] using res ⟨i,by simpa [Mark.Batch.caps,Mark.fields] using hi⟩

end GraphAlgorithms.Congestion.Network.Traversal
