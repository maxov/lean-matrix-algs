import Algorithms.Graph.FairFlow.SpokesOn
import Algorithms.Graph.FairFlow.ActiveWeight
import Algorithms.Matrix.Vector.AdjacentRows

/-! Replace the supply and the two weight columns by the three arc
capacities of the trimming instance. No further array is needed. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Network V E} {P : V → V} {A R : Finset V} {s : D} {w p : ℕ}

def trimCaps (G : Network V E) (P : V → V) (A R : Finset V) (b : ℕ) :=
  G.trimSpokes P A R (1/(4*2)) (conductance b) (conductance b/16)

def trimSpokesBlock (b : ℕ) : Block :=
  let φ := roundConductance b
  .seq (.op (.copy 4 22)) <| .seq (Kernel.addNext (1/(4*2)*φ))
    (.seq (Kernel.scaleRow (12*φ)) (Kernel.scaleRow (φ/16)))

theorem trimSpokesBlock_spec (b : ℕ) (h : Kernel.Bounds s A.card)
    (ptr : s.regs 22 = .inl p) (room : p+3*A.card < 2^w)
    (supply : OutputsSlice s.mem p (column A (G.trimSupply A R)))
    (mass : OutputsSlice s.mem (p+A.card) (column A (G.rootWeight P A)))
    (root : OutputsSlice s.mem (p+A.card+A.card) (column A (remainingWeight G P (A \ R)))) :
    ∃ t, ExecWithin w (trimSpokesBlock b) s t (27*A.card+17) ∧
      SpokesOn A (A \ R) (trimCaps G P A R b) (trimAddress p A.card) t.mem ∧
      Kernel.Outside s t p (3*A.card) := by
  let φ := roundConductance b
  have init := exec_copy (dst := 4) ptr (by omega : p < 2^w)
  let d := s.set 4 (.inl p)
  have sz := Fintype.card_coe A
  have cur : Kernel.RowCursor (Fintype.card ↥A) p d := ⟨⟨h.one,by rw [sz]; exact h.len⟩,rfl⟩
  rw [column_iff] at supply mass root
  have first : p+A.card = p+Fintype.card ↥A := by rw [sz]
  have second : p+A.card+A.card = p+Fintype.card ↥A+Fintype.card ↥A := by rw [sz]
  rw [first] at mass
  rw [second] at root
  obtain ⟨u,src,next,source,k⟩ := cur.addNext (1/(4*2)*φ) (by omega : p+_+_ < 2^w)
    supply mass
  obtain ⟨v,dst,after,sink,fr⟩ := next.scaleRow (x := COO.pack A (G.rootWeight P A) ∘ physical A) (12*φ) (by omega : p+_+_ < 2^w)
    (fun j => (k _ (.inr (by omega))).trans (mass j))
  obtain ⟨t,hub,_,weight,safe⟩ := after.scaleRow (x := COO.pack A (remainingWeight G P (A \ R)) ∘ physical A) (φ/16) (by omega : p+_+_+_ < 2^w)
    (fun j => (fr _ (.inr (by omega))).trans ((k _ (.inr (by omega))).trans (root j)))
  refine ⟨t,(init.within.seq (src.seq (dst.seq hub))).mono (by omega),?_,
    fun j hj => (safe j (by omega)).trans ((fr j (by omega)).trans (k j (by omega)))⟩
  rintro (_|(_|_))
  · refine ⟨fun v => ((φ/16:ℚ):ℝ) * remainingWeight G P (A \ R) v,?_,?_⟩
    · rw [column_iff,trimAddress,second]
      exact weight
    intro v hv
    simp [remainingWeight,hv,trimCaps,Network.trimSpokes,spokes,φ,roundConductance_eq]
  · refine ⟨fun v => ((12*φ:ℚ):ℝ) * G.rootWeight P A v,?_,?_⟩
    · rw [column_iff,trimAddress,first]
      exact fun j => (safe _ (.inl (by omega))).trans (sink j)
    intro v hv
    simp [trimCaps,Network.trimSpokes,spokes,trimSink,(mem_sdiff.mp hv).2,φ,roundConductance_eq]
  refine ⟨fun v => G.trimSupply A R v + ((1/(4*2)*φ:ℚ):ℝ) * G.rootWeight P A v,?_,?_⟩
  · rw [column_iff,trimAddress]
    exact fun j => (safe _ (.inl (by omega))).trans ((fr _ (.inl (by omega))).trans (source j))
  intro v _
  simp [trimCaps,Network.trimSpokes,spokes,trimSource,φ,roundConductance_eq]

end GraphAlgorithms.Congestion.Network.Traversal
