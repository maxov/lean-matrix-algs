import Algorithms.Graph.Basic.Theory
import Mathlib.Data.Sym.Card

/-! Recognize parallel edges independently of their stored orientations. -/
namespace GraphAlgorithms.Graph
variable {n m : ℕ}

/-- Distinct edges have distinct unordered endpoint pairs, regardless of weight.
Loop-freeness is a separate condition. -/
def NoParallelEdges (G : Graph n m) : Prop :=
  Function.Injective (fun e => s(G.src e, G.dst e))

theorem NoParallelEdges.edge_count_le {G : Graph n m} (h : G.NoParallelEdges)
    (loopfree : ∀ e, G.src e ≠ G.dst e) : m ≤ n.choose 2 := by
  let endpoints : Fin m → {p : Sym2 (Fin n) // ¬p.IsDiag} :=
    fun e => ⟨s(G.src e, G.dst e), fun diag => loopfree e (Sym2.mk_isDiag_iff.mp diag)⟩
  have inj : Function.Injective endpoints := fun _ _ eq => h (congrArg Subtype.val eq)
  simpa only [Sym2.card_subtype_not_diag, Fintype.card_fin] using
    Fintype.card_le_of_injective endpoints inj

end GraphAlgorithms.Graph
