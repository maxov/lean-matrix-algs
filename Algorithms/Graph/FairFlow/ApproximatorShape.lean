import Algorithms.Graph.FairFlow.VerifiedApproximator

/-! Two networks of the same dimensions and scale share one program.
Even the forest initialization and header depend only on sizes. -/
namespace GraphAlgorithms.Congestion.Network
open Traversal Regional Extractor RAMLib.Algebraic
variable {V E V' E' : Type} [Fintype V] [Fintype E] [Fintype V'] [Fintype E']
    {G : Network V E} {H : Network V' E'}

theorem approximator_shape (n : Fintype.card V = Fintype.card V')
    (m : Fintype.card E = Fintype.card E')
    (k : Fintype.card ↥(live G.cap) = Fintype.card ↥(live H.cap))
    (b : G.autoBits = H.autoBits) :
    G.approximatorCode = H.approximatorCode ∧ G.approximatorLimit = H.approximatorLimit := by
  simp only [approximatorCode, approximatorLimit, forestCode, forestLimit, extractionCode,
    matchBase, pruneLimit, pruneBase, approxSpace, splitSpace, historySpace, regionalSpace,
    transferSpace, hierarchyBase, tableStart, forestSpace, withForest, reserveForest,
    initializeForest, writeEmpty, extractFlow, scanMatch, finishForest, useForest, readForest,
    sealInput, sparseTemplate, args, LayoutData.start, LayoutData.nodes, initialLayout,
    Extractor.layout, Extractor.width, Extractor.span, PathStore.endLinks, PathNode.limit,
    PathLookup.Layout.buffer, PathNode.arena, pathWidth, n, m, k, b, and_self]

/-- The original graph is runtime data. The shape selects a common
instruction sequence, word width and timeout for all such inputs. -/
theorem same_approximator (n : Fintype.card V = Fintype.card V')
    (m : Fintype.card E = Fintype.card E')
    (k : Fintype.card ↥(live G.cap) = Fintype.card ↥(live H.cap))
    (b : G.autoBits = H.autoBits) :
    programUsing G.approximatorCode = programUsing H.approximatorCode ∧
    G.widthUsing G.approximatorCode G.approximatorLimit =
      H.widthUsing H.approximatorCode H.approximatorLimit ∧
    G.approxTime (approximatorRate G.autoBits) = H.approxTime (approximatorRate H.autoBits) := by
  obtain ⟨code, limit⟩ := approximator_shape n m k b
  simp only [widthUsing, approxTime, n, m, k, b, code, limit, and_self]

end GraphAlgorithms.Congestion.Network
