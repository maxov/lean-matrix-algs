import Algorithms.Graph.FairFlow.SpokeForms

/-! Store the three columns of capacities together in regional order.
No sorting or relabeling of vertices is needed between the passes. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms Kernel.WeightedAffine Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Network V E} {P : V → V} {A W L : Finset V} {s : D} {w p q r z : ℕ}

def SpokeRows (A : Finset V) (c : Option Bool → V → ℝ) (z : ℕ) (mem : ℕ → ℕ ⊕ ℝ) :=
  ∀ i, OutputsSlice mem (z+(spokeIndex i).val*A.card) (column A (c i))

def storeSpokes (b : ℕ) := rows (spokeForms (roundTolerance b) (roundConductance b))

theorem storeSpokes_spec (b : ℕ) (sub : L ⊆ W) (h : Kernel.Bounds s A.card)
    (act : s.regs 6 = .inl p) (side : s.regs 5 = .inl q) (src : s.regs 7 = .inl r)
    (dst : s.regs 4 = .inl z) (hp : p+A.card ≤ z) (hq : q+A.card ≤ z)
    (hr : r+A.card ≤ z) (fit : z+3*A.card < 2^w)
    (active : OutputsSlice s.mem p (flags A W)) (selected : OutputsSlice s.mem q (flags A L))
    (mass : OutputsSlice s.mem r (column A (G.rootWeight P A))) :
    ∃ t, ExecWithin w (storeSpokes b) s t (48*A.card+21) ∧
      t.regs 4 = .inl (z+3*A.card) ∧ Kernel.Outside s t z (3*A.card) ∧
      SpokeRows A (G.gameSpokes P A W L (tolerance (gameRounds b (confidence b b)))
        (conductance b)) z t.mem := by
  let fs := spokeForms (roundTolerance b) (roundConductance b)
  have len : fs.length = 3 := rfl
  have sz := Fintype.card_coe A
  have inputs : Kernel.WeightedAffine.Input s z (Congestion.selected A W ∘ physical A)
      (Congestion.selected A L ∘ physical A) (COO.pack A (G.rootWeight P A) ∘ physical A) :=
    ⟨by rwa [sz],p,q,r,act,side,src,by omega,by omega,by omega,
      (column_iff _).mp active,(column_iff _).mp selected,(column_iff _).mp mass⟩
  obtain ⟨t,run,stop,fr,res⟩ := rows_spec (w := w) fs inputs dst (by rwa [len,sz])
  rw [len,sz] at run stop fr
  refine ⟨t,run.mono (by omega),stop,fr,?_⟩
  intro i
  rw [column_iff,← roundTolerance_eq,← roundConductance_eq]
  have row := res (spokeIndex i)
  rw [show z+(spokeIndex i).val*A.card = z+(spokeIndex i).val*Fintype.card ↥A by rw [sz]]
  convert row using 1
  funext j
  exact (spoke_eval G P A (roundTolerance b) (roundConductance b) sub i (A.equivFin.symm (physical A j))).symm

end GraphAlgorithms.Congestion.Network.Traversal
