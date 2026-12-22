import Algorithms.Graph.Congestion.InitWeight
import Algorithms.Graph.Congestion.RunHierarchy

/-! Place the identity partition immediately above the label scratch
and compute the stack base for the first hierarchy pass. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Sequence RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [DecidableEq V] [Fintype V] {G : Network V E}
    {a m w p b r : ℕ} {order : Fin m ≃ E} {s t : D}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
local notation "top" => Incidences.limit a N m

def seed : Block :=
  .seq (.op (.alu .wordAdd 4 ![4,2])) <| .seq (.op (.alu .wordAdd 16 ![4,2])) <|
  .seq (.op (.alu .wordAdd 16 ![16,2])) Levels.identity

theorem seed_spec {n : ℕ} (zero : s.regs 0 = .inl 0) (head : Kernel.Bounds s n)
    (ptr : s.regs 4 = .inl p) (dep : s.regs 15 = .inl (depth b))
    (room : p+n+n+n < 2^w) :
    ∃ t, ExecWithin w seed s t (n*6+6) ∧ Header (layout n b (p+n+n) 0) t ∧
      OutputsSlice t.mem (p+n) (Levels.words (n := n) id) ∧ Kernel.Outside s t (p+n) n := by
  have move := exec_wordAdd (dst := 4) ptr head.len (by omega : p+n < 2^w)
  let u := s.set 4 (.inl (p+n))
  have next := exec_wordAdd (x := u) (dst := 16) (a := 4) (b := 2) (u := p+n) (v := n)
    rfl head.len (by omega : p+n+n < 2^w)
  let v := u.set 16 (.inl (p+n+n))
  have base := exec_wordAdd (x := v) (dst := 16) (a := 16) (b := 2) (u := p+n+n) (v := n)
    rfl head.len room
  let d := v.set 16 (.inl (p+n+n+n))
  obtain ⟨t,write,first,k,fr⟩ := Levels.identity_spec (s := d) (n := n) (p := p+n)
    ⟨head.one,head.len⟩ rfl (by omega : n < 2^w) (by omega)
  refine ⟨t,(move.within.seq (next.within.seq (base.within.seq write))).mono (by omega),
    ⟨(k _ (by decide)).trans zero,(k _ (by decide)).trans head.one,
      (k _ (by decide)).trans head.len,(k _ (by decide)).trans dep,?_⟩,first,fr⟩
  simp only [layout,zero_mul,add_zero]
  exact k 16 (by decide)

def setupHierarchy : Block := .seq Incidences.build (.seq initWeight seed)

theorem setupHierarchy_spec (input : Incidences.Input s N a p)
    (data : OutputsSlice s.mem p (G.indexedBy order).cells)
    (dep : s.regs 15 = .inl (depth b)) (sep : p+3*m+3 ≤ a)
    (room : top+N+N+N < 2^w) :
    ∃ t, ExecWithin w setupHierarchy s t (N*18+m*27+33) ∧
      WeightInput G enumV (Incidences.lists G order) a top w t ∧
      Header (layout N b (top+N+N) 0) t ∧ OutputsSlice t.mem (top+N) (Refinement.row enumV id) ∧
      ∀ j, 3 ≤ j → j < a ∨ top+N+N ≤ j → t.mem j = s.mem j := by
  have le : a ≤ top := by unfold Incidences.limit; omega
  obtain ⟨u,build,ready,edges,depthU,fr⟩ := Incidences.build_spec input data sep (by omega : top < 2^w)
  obtain ⟨v,start,weights,zero,head,ptr,depthV,keep⟩ :=
    initWeight_spec ready edges (by omega) (by omega : top+N < 2^w)
  obtain ⟨t,run,ok,first,rest⟩ := seed_spec zero head ptr (depthV.trans (depthU.trans dep)) room
  refine ⟨_,(build.within.seq (start.within.seq run)).mono (by omega),
    weights.keep (fun j hj => rest j (.inl hj)),ok,?_,?_⟩
  · rw [Refinement.row,show labels enumV id = id by funext i; simp [labels]]
    exact first
  intro j lo hj
  exact (rest j (by omega)).trans ((keep j lo (by omega)).trans
    (fr j (by unfold Incidences.limit at hj; omega)))

end GraphAlgorithms.Congestion.Network.Traversal
