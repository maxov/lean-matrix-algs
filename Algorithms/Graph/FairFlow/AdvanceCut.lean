import Algorithms.Graph.FairFlow.CutColumn

/-! Advance the input label cursor and the output capacity cursor by
one full vertex row. The identity list survives all iterations. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Algebraic RAMLib.Sequence Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Network V E}
    {w r c j a p z : ℕ} {s t : D} {q : Buckets V (E ⊕ E)} {P : V → V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V

structure CutInput (G : Network V E) (q : Buckets V (E ⊕ E)) (w a p j : ℕ) (s : D) :
    Prop extends WeightInput G (Fintype.equivFin V) q a p w s, Kernel.Bounds s (Fintype.card V) where
  zero : s.regs 0 = .inl 0
  tmp : s.regs 15 = .inl (j+Fintype.card V)
  ids : OutputsSlice s.mem j (vertices (Fintype.equivFin V) univ)

def beforeCut : Block :=
  .seq (.op (.alu .wordSub 14 ![15,2])) <| .seq (.op (.alu .wordAdd 16 ![17,2]))
    (.op (.alu .wordAdd 16 ![16,2]))

def advanceCut : Block :=
  .seq beforeCut <| .seq cutColumn <| .seq (.op (.alu .wordAdd 17 ![17,2]))
    (.op (.alu .wordAdd 18 ![18,2]))

theorem CutInput.advance (h : CutInput G q w a p j s) (adj : G.Adjacency q)
    (ptr : s.regs 17 = .inl r) (out : s.regs 18 = .inl c)
    (sep : p+N ≤ r) (low : r+N ≤ c) (high : c+N ≤ j)
    (room : j+N+N+N < 2^w) (row : OutputsSlice s.mem r (Refinement.row enumV P)) :
    ∃ t, ExecWithin w advanceCut s t (29*G.regionSize univ+24*N+41) ∧
      CutInput G q w a p j t ∧ t.regs 17 = .inl (r+N) ∧ t.regs 18 = .inl (c+N) ∧
      OutputsSlice t.mem c (pruneBatch G P).caps ∧
      (∀ i, i < c ∨ c+N ≤ i → i < j+N ∨ j+N+N+N ≤ i → t.mem i = s.mem i) := by
  have read := exec_wordSub (w := w) (dst := 14) h.tmp h.len (by omega) (by omega)
  rw [Nat.add_sub_cancel] at read
  have before : ∃ d, Exec w beforeCut s d 3 ∧ d.regs 14 = .inl j ∧
      d.regs 16 = .inl (r+N+N) ∧ d.mem = s.mem := by
    exact ⟨_,thenDo 2 read <| thenDo 1 (exec_wordAdd (u := r) (v := N)
      (by exact ptr) (by exact h.len) (by omega))
        (exec_wordAdd (u := r+N) (v := N) rfl (by exact h.len) (by omega)),rfl,rfl,rfl⟩
  obtain ⟨d,prep,ids,base,mem⟩ := before
  have k := Frame.saved prep.within
  have input := h.toWeightInput.keep (t := d) (fun i _ => congrFun mem i)
  obtain ⟨u,go,values,safe⟩ := input.cutColumn adj ((k 0 (by decide)).trans h.zero)
    ⟨(k 1 (by decide)).trans h.one,(k 2 (by decide)).trans h.len⟩ base ids
    ((k 15 (by decide)).trans h.tmp) ((k 17 (by decide)).trans ptr)
    ((k 18 (by decide)).trans out) sep low high room (by rw [mem]; exact row)
    (by rw [mem]; exact h.ids)
  have keep := Frame.saved (prep.within.seq go)
  have n := (keep 2 (by rfl)).trans h.len
  have left := exec_wordAdd (dst := 17) ((keep 17 (by rfl)).trans ptr) n (by omega : r+N < 2^w)
  have right := exec_wordAdd (x := u.set 17 (.inl (r+N))) (a := 18) (b := 2) (dst := 18)
    (u := c) (v := N) ((keep 18 (by rfl)).trans out) n (by omega : c+N < 2^w)
  let v := (u.set 17 (.inl (r+N))).set 18 (.inl (c+N))
  have run : ExecWithin w advanceCut s v (29*G.regionSize univ+24*N+41) :=
    (prep.within.seq (go.seq (left.seq right).within)).mono (by omega)
  have fr (i) (hi : i < c ∨ c+N ≤ i) (hj : i < j+N ∨ j+N+N+N ≤ i) :
      v.mem i = s.mem i := (safe i hi hj).trans (congrFun mem _)
  have saved := Frame.saved run
  refine ⟨v,run,⟨h.toWeightInput.keep (fun i hi => fr i (by omega) (by omega)),
    ⟨(saved 1 (by decide)).trans h.one,(saved 2 (by decide)).trans h.len⟩,
    (saved 0 (by decide)).trans h.zero,(saved 15 (by decide)).trans h.tmp,?_⟩,rfl,rfl,values,fr⟩
  apply Algebraic.Record.keepSlice h.ids
  intro i hi hj
  rw [vertices_length,card_univ] at hj
  exact fr i (by omega) (by omega)

end GraphAlgorithms.Congestion.Network.Traversal
