import Algorithms.Graph.Congestion.Theory.LocalPrune
import Algorithms.Graph.Congestion.Theory.Build
import Algorithms.Graph.Congestion.Theory.History

/-! Reference choices for the two subroutines. The transition consumes
only the projected vector and the active set. The full matrix remains
a convenient specification of future projections. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset Classical
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  (G : Network V E)

variable (ps : List (V → V)) (b : ℕ) (A R : Finset V)

def pruned := R ∪ (G.pruneScan ps A R (conductance b) (8*depth b)).1

theorem pruned_eq :
    G.pruned ps b A R = R ∪ G.removed A R (conductance b) (8*depth b) (levels id ps) := by
  rw [pruned,G.pruneScan_spec]

variable [FairRoutine V E]

def trimAt (T : Finset V) (h : 0 < conductance b) :=
  let φ := conductance b
  let P := last id ps
  let sep := FairRoutine.solve G ps (A \ T) (G.trimSpokes P A T (1/(4*2)) φ (φ/16))
    (G.trim_nonneg P A T (by norm_num) h.le (by unfold φ; positivity))
    (3/2) (by norm_num) (by norm_num)
  expanded A T sep.val.1

/-- The pruned instance makes a single fair call. The terminal cut,
together with the pruned region, determines the result. -/
def trim :=
  if h : 0 < conductance b then G.trimAt ps b A (G.pruned ps b A R) h
  else R

variable {G ps b A R}

theorem Input.trim (g : G.Input b) (sub : R ⊆ A)
    (flow : G.BoundaryFlow (last id ps) A (8*depth b)) :
    G.Trimmed (last id ps) A R (G.trim ps b A R) (conductance b) (1/(4*2)) := by
  obtain ⟨hp,sm,_⟩ := parameters g.pos 1
  let φ := conductance b
  let T := R ∪ G.removed A R (conductance b) (8*depth b) (levels id ps)
  let P := last id ps
  let sep := FairRoutine.solve G ps (A \ T) (G.trimSpokes P A T (1/(4*2)) φ (φ/16))
    (G.trim_nonneg P A T (by norm_num) hp.le (by unfold φ; positivity))
    (3/2) (by norm_num) (by norm_num)
  rw [Network.trim,dite_eq_left hp]
  rw [pruned_eq]
  exact trimming flow sub (by norm_num) hp.le (by positivity : 0 ≤ conductance b/16)
    (by linarith) (by linarith) sep.val.1 sep.val.2 sep.property

end GraphAlgorithms.Congestion.Network
