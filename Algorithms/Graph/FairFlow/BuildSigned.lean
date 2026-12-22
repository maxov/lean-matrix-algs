import Algorithms.Matrix.Workspace.PairRows
import Algorithms.Graph.FairFlow.PairPattern
import Algorithms.Graph.FairFlow.BuildSeed

/-! Both expansions read the same seed page, which remains available
for computing and orienting the initial cut. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.COO
open MatrixAlgorithms.Indexed.PairRows Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I J : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype J]
  {G : Network V E} {C : I → Finset V} {o : Layered C J} {u : V}
  {N w : ℕ} {s : Machine}

def makeSigned : Workspace.Program :=
  .seq (pairRows .matrix 5 3 41 55) (pairRows .keys 5 8 41 55)

theorem makeSigned_spec (dim : G.Dimensions C N) (ready : Workspace.Ready w (stride N) s)
    (h : Tables G C o u (stride N) s) (half : get s 41 = .inr (1/2))
    (seed : Packed (stride N) s 5 (seedCells o u)) :
    ∃ t, ExecWithin w makeSigned s t (pairTime C) ∧
      Pattern C (stride N) t ∧ ∃ d, Changed (stride N) s d 3 ∧ Changed (stride N) d t 8 := by
  have cap := ready.fit
  have := dim.vertices
  have := dim.entries
  have := dim.rows
  unfold stride at cap
  have small : 2*Fintype.card (Option I) < 2^w := by rw [Fintype.card_option]; omega
  have fit : Fintype.card V < 2^w := by omega
  have count : get s 55 = .inl (((seedPositions o u).filter keep).length*2) := by
    obtain ⟨_,eq⟩ := signedPositions_order o u
    rw [h.count,paired_count,eq,List.length_ofFn]; rfl
  obtain ⟨π,signed,cost⟩ := signedCells_eq o u
  have matrix := (paired_matrix o u).trans signed
  have index := (paired_keys o u).trans cost
  obtain ⟨d,run,out,e⟩ := pairRows_spec .matrix ready (by decide : (5 : Page) ≠ 3)
    half count seed small fit (by rw [matrix]; exact (triples_size _).trans_lt (testsFit dim))
  obtain ⟨t,pass,keys,f⟩ := pairRows_spec .keys (e.ready ready) (by decide : (5 : Page) ≠ 8)
    ((congrFun e.regs _).trans half) ((congrFun e.regs _).trans count)
    (e.packed seed (by decide)) small fit (by
      rw [index,keys,List.length_ofFn,nz,balance_size,stride]; omega)
  rw [matrix] at out
  rw [index] at keys
  refine ⟨_,(run.seq pass).mono ?_,⟨π,f.packed out (by decide),keys⟩,_,e,f⟩
  obtain ⟨_,eq⟩ := seedPositions_order o u
  simp only [Output.time,eq,List.length_ofFn,seed_size,pairTime]
  omega

end GraphAlgorithms.Congestion.Network.Balance
