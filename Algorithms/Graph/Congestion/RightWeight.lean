import Algorithms.Graph.Congestion.Weighs
import Algorithms.Machine.Record.WithSaved

/-! Measure the right child before deciding whether it recurses. The
temporary partition leaves the pending array untouched. The parent's
registers fit in the space reserved for the two child descriptors. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Sequence RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    {G : Network V E} {n w a p r j b k endAt : ℕ} {s : D} {e : V ≃ Fin n}
    {q : Buckets V (E ⊕ E)} {P : V → V} {l : Layout n} {A B : Finset V}

def readRight : Block :=
  .seq routeChildren <| .seq (.op (.copy 14 13)) <| .seq (.op (.alu .wordSub 2 ![5,13])) <|
  .seq weigh (.op (.alu .add 9 ![8,11]))

theorem WeightInput.readRight (h : WeightInput G e q a p w s) (adj : G.Adjacency q)
    (room : l.Fits w) (addr : l.base = r+n+n) (sep : p+n ≤ r)
    (row : OutputsSlice s.mem r (Refinement.row e P)) (sub : B ⊆ A)
    (fixed : Fixed l s) (base : s.regs 6 = .inl l.mask) (zero : s.regs 11 = .inr 0)
    (mask : ∀ v ∈ A, s.mem (l.mask+(e v).val) = .inr (if v ∈ B then 1 else 0))
    (cur : s.regs 14 = .inl j) (len : s.regs 2 = .inl A.card) (gap : j+A.card ≤ l.mask)
    (src : OutputsSlice s.mem j (vertices e A)) :
    ∃ t, ExecWithin w Traversal.readRight s t (49*G.regionSize A+33) ∧
      t.regs 9 = .inr (G.weight P (A \ B)) ∧ t.regs 11 = .inr 0 ∧
      Kernel.Outside s t l.tmp A.card := by
  have le := room.bounds
  have small : A.card ≤ n := (card_le_univ _).trans_eq ((Fintype.card_congr e).trans (Fintype.card_fin _))
  have fit : l.tmp+A.card < 2^w := (Nat.add_le_add_left small l.tmp).trans_lt room
  obtain ⟨z,split,mid,last,_,right,fr⟩ := routeChildren_spec e sub fixed.one base zero mask
    cur len fixed.tmp le_rfl (by omega) fit src
  have count := card_sdiff_add_card_eq_card sub
  have copy := exec_copy (dst := 14) mid (by omega : l.tmp+B.card < 2^w)
  have size := exec_wordSub (s := z.set 14 (.inl (l.tmp+B.card))) (dst := 2)
    (a := 5) (b := 13) (i := l.tmp+A.card) (j := l.tmp+B.card) last mid fit (by omega)
  rw [show l.tmp+A.card-(l.tmp+B.card) = (A \ B).card by omega] at size
  let d := (z.set 14 (.inl (l.tmp+B.card))).set 2 (.inl (A \ B).card)
  have input : WeightInput G e q a p w d := h.keep (fun i hi => fr i (.inl (by omega)))
  have prev : OutputsSlice d.mem r (Refinement.row e P) := by
    apply Algebraic.Record.keepSlice row
    intro i _ hi
    rw [Refinement.row_length] at hi
    exact fr i (.inl (by omega))
  obtain ⟨t,go,mem,total,z0⟩ := input.weigh adj
    ((Frame.saved split 0 (by decide)).trans fixed.zero)
    ((Frame.saved split 1 (by decide)).trans fixed.one)
    ((Frame.saved split 16 (by decide)).trans (fixed.base.trans (by rw [addr])))
    (j := l.tmp+B.card) (A := A \ B) rfl rfl sep (by omega) (by omega : l.tmp+B.card+(A \ B).card < 2^w)
    prev right
  have result := exec_add (dst := 9) (w := w) total z0
  rw [add_zero] at result
  have smaller := G.region_mono (sdiff_subset : A \ B ⊆ A)
  have control := G.induced_size A
  exact ⟨_,(split.seq (copy.within.seq (size.within.seq (go.seq result.within)))).mono (by omega),
    by simp [Data.set],z0,fun i hi => (congrFun mem i).trans (fr i hi)⟩

end GraphAlgorithms.Congestion.Network.Traversal
