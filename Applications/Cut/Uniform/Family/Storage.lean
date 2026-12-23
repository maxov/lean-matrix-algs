import Applications.Cut.Uniform.Family.Dimensions
import Algorithms.Graph.FairFlow.CompilerGrowth

/-! Address bounds for the sign phase and hierarchy builder. -/
noncomputable section
namespace UniformCut.RAM.Family.Dimensions
open GraphAlgorithms MatrixAlgorithms SparseTests Routing.Partitions RAMLib.Growth
open GraphAlgorithms.Congestion.Network Traversal Regional

private theorem sizes :
    Compiler.Sizes Dimensions.n (fun d => Fin d.n) (fun d => Fin d.m) Dimensions.b := by
  exact ⟨by simpa only [Fintype.card_fin] using n_poly,
    by simpa only [Fintype.card_fin] using m_poly,b_poly⟩

theorem rows_poly : Poly fun d => Family.rows d.n d.m d.b :=
  sizes.row_base (fun _ => Finset.univ)

theorem compiler : Poly fun d =>
    Compiler.reserved (Fin d.n) (Finset.univ : Finset (Fin d.m)) d.b :=
  sizes.space (fun _ => Finset.univ)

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
