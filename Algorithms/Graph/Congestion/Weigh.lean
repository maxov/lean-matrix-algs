import Algorithms.Graph.Congestion.WithLabels

/-! Activate only the current region's labels, scan the incidence
lists, and restore every touched sentinel. Successive calls can use
the same label table, even across levels and with empty regions. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Sequence RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    {G : Network V E} {n w a p r j : ℕ} {s t : D} {e : V ≃ Fin n}
    {q : Buckets V (E ⊕ E)} {P : V → V} {A : Finset V}

def weigh : Block := withLabels measure

theorem WeightInput.weigh (h : WeightInput G e q a p w s) (adj : G.Adjacency q)
    (zero : s.regs 0 = .inl 0) (one : s.regs 1 = .inl 1) (base : s.regs 16 = .inl (r+n+n))
    (cur : s.regs 14 = .inl j) (len : s.regs 2 = .inl A.card) (sep : p+n ≤ r)
    (gap : r+n+n ≤ j) (fit : j+A.card < 2^w)
    (row : OutputsSlice s.mem r (Refinement.row e P)) (src : OutputsSlice s.mem j (vertices e A)) :
    ∃ t, ExecWithin w Traversal.weigh s t (29*G.regionSize A+20) ∧ t.mem = s.mem ∧
      t.regs 8 = .inr (G.weight P A) ∧ t.regs 11 = .inr 0 := by
  let Q (v : D) := v.regs 8 = .inr (G.weight P A) ∧ v.regs 11 = .inr 0
  obtain ⟨t,go,mem,v,⟨total,z⟩,same,keep,_⟩ := h.visit (body := measure) (count := 0)
    (cost := G.regionSize A*13+6) zero one base cur len sep gap fit row src le_rfl Q (by
      intro u below ptr count _ data
      obtain ⟨v,scan,mem,total,z,stop⟩ := measure_spec adj
        (below u (fun _ _ => rfl) (fun _ _ => rfl)) (by omega) ptr count fit data
      exact ⟨v,scan,stop,fun i _ => congrFun mem i,total,z⟩) (by decide)
  have := G.induced_size A
  exact ⟨t,go.mono (by omega),funext (fun i => mem i (by omega)),same.trans total,keep.trans z⟩

end GraphAlgorithms.Congestion.Network.Traversal
