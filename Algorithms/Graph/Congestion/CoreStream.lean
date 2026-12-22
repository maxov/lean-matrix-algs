import Algorithms.Foundations.Sequence.ScanOrder
import Algorithms.Graph.Congestion.Theory.MapVertices
import Algorithms.Graph.Congestion.Theory.Reindex
import Algorithms.Graph.Congestion.Theory.Core
import Algorithms.Graph.Incidence.Layout
import Algorithms.Matrix.Sparse.NumberedStream

/-! A scan of the live edges with a caller-supplied vertex numbering
produces exactly the three arrays read by a solver on the compact graph. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms RAMLib.Sequence
variable {V E : Type} [DecidableEq E] [Fintype E] {G : Network V E}
    {U : Finset V} {xs : List E}

def arc (G : Network V E) (i : E) := (G.src i,G.dst i,G.cap i)

theorem core_cells (h : G.Supported U) (scan : Enumerates (live G.cap) xs)
    (e : Equiv.Perm ↥U) (addr : V → ℕ)
    (key : ∀ v : U, (Fintype.equivFin ↥U (e v)).val = addr v) :
    (((core h).mapVertices e).reindex (orderPerm scan.order)).indexed.cells =
      COO.triplesEnc.encode (COO.numbered addr addr (xs.map G.arc)) := by
  rw [indexed_reindex,Graph.cells]
  apply congrArg COO.triplesEnc.encode
  simp only [Graph.coords,COO.triples,indices,indexedBy,mapVertices,core,Function.comp_apply,
    key,COO.numbered,List.map_map]
  exact congrArg₂ Prod.mk (scan.read (addr ∘ G.src))
    (congrArg₂ Prod.mk (scan.read (addr ∘ G.dst)) (scan.read G.cap))

end GraphAlgorithms.Congestion.Network
