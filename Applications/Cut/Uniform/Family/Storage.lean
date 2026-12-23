import Applications.Cut.Uniform.Family.Dimensions

/-! Address bounds for the sign phase and hierarchy builder. -/
noncomputable section
namespace UniformCut.RAM.Family.Dimensions
open GraphAlgorithms MatrixAlgorithms SparseTests Routing.Partitions RAMLib.Growth
open GraphAlgorithms.Congestion.Network Traversal Regional

theorem extractor : Log fun d => Extractor.width (Fin d.n) (↥(Finset.univ : Finset (Fin d.m))) := by
  simp only [Extractor.width,Fintype.card_coe,Finset.card_univ,Fintype.card_fin]
  exact (((Logarithmic.const 1).add (n_poly.add m_poly).log).mul 2).add (Logarithmic.const 18)

theorem layout : Poly fun d => (initialLayout (Fin d.n) (↥(Finset.univ : Finset (Fin d.m)))).scratch := by
  refine extractor.pow_two.mono fun d => ?_
  have room := Extractor.room (Fintype.equivFin (Fin d.n)).toEmbedding
    (Fintype.equivFin (↥(Finset.univ : Finset (Fin d.m)))).toEmbedding
  let l := initialLayout (Fin d.n) (↥(Finset.univ : Finset (Fin d.m)))
  have eq : l.output = l.scratch+1+Fintype.card (Fin d.n)+1+Fintype.card (Fin d.n)+1 := rfl
  change l.output + _ + 20 < _ at room
  change l.scratch ≤ _
  omega

theorem rows_poly : Poly fun d => Family.rows d.n d.m d.b := by
  simp only [Family.rows,Compiler.rows,Compiler.table,rowsAt,Incidences.limit,directory,
    signBase,signCount,depth,gameRounds,confidence,Fintype.card_coe,Finset.card_univ,Fintype.card_fin]
  bound_dimensions

theorem arena_poly : Poly fun d =>
    Compiler.prune (Fin d.n) (Finset.univ : Finset (Fin d.m)) d.b := by
  have hex := extractor.pow_two
  have hr := rows_poly
  unfold Family.rows at hr
  simp only [Compiler.prune,Compiler.region,Compiler.transfer,Compiler.proposal,Compiler.arena,
    Compiler.history,proposalSpace,rowPitch,LevelOrder.pitch,LevelOrder.records,Balance.stride,
    forestSpace,forestRate,sideSpace,finishLimit,Traversal.bound,depth,gameRounds,confidence,
    Fintype.card_coe,Finset.card_univ,Fintype.card_fin]
  bound_dimensions

theorem compiler : Poly fun d =>
    Compiler.reserved (Fin d.n) (Finset.univ : Finset (Fin d.m)) d.b := by
  have hp := arena_poly
  have hl := layout
  simp only [Compiler.reserved,Compiler.storage,Compiler.limit,Compiler.table,testLimit,cutLimit,
    signBase,signCount,depth,gameRounds,confidence,Fintype.card_coe,Finset.card_univ,Fintype.card_fin]
  bound_dimensions

theorem owners : Poly fun d => Owners.limit d.n d.m (d.b+1) := by
  simp only [Owners.limit,Owners.capacity,Owners.columns,Owners.start,Owners.table,Owners.fields,
    COO.columns]
  bound_dimensions

theorem space_poly : Poly fun d => space d.n d.m d.b := by
  have hc := compiler
  have ho := owners
  have hr := rows_poly
  simp only [space,scratch,Owners.ceiling,Fintype.card_fin]
  bound_dimensions

theorem base_poly : Poly fun d => base d.n d.m := by
  apply Polynomial.max _ (supremum space_poly)
  apply coo.add
  unfold Kruskal.space
  bound_dimensions

end UniformCut.RAM.Family.Dimensions
