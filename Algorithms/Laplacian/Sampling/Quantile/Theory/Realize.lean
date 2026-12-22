import Algorithms.Laplacian.Elimination.Theory.Incidence.Bins
import Algorithms.Laplacian.Elimination.Theory.Star

/-! Interpret an array of exact indices in the existing star interface.
The representatives are used only to name the resulting edges. -/
namespace GraphAlgorithms.Quantile
open MatrixAlgorithms (Vec)
open Elim
noncomputable section
variable {n : ℕ}

def representative (w : Vec n) (i : Fin n) := cum w i.val / cum w n

def realize (w : Vec n) (hw : ∀ i, 0 < w i) (t : Tape n) : Input :=
  ⟨n,w,fun i => representative w (t i).1,
    fun i => representative (fun _ : Fin n => 1) (t i).2,hw,
    fun i => (Incidence.endpoint_mem w hw (t i).1).1,fun i => (Incidence.endpoint_mem _ (fun _ => one_pos) (t i).2).1⟩

theorem pairs (w : Vec n) (hw : ∀ i, 0 < w i) (t : Tape n) : (realize w hw t).pairs = t := by
  funext i
  exact Prod.ext (((realize w hw t).pick_iff false i _).mpr (Incidence.endpoint_mem w hw (t i).1).2)
    (((realize w hw t).pick_iff true i _).mpr (Incidence.endpoint_mem _ (fun _ => one_pos) (t i).2).2)

def sampled (L : Bag n) (k : Fin n) (t : Tape (degree L k)) : Star n :=
  ⟨realize _ (weights_pos L k) t,endpoint L k⟩

theorem edges (L : Bag n) (k : Fin n) (t : Tape (degree L k)) :
    List.ofFn (sampled L k t).edge = batch L k t := by
  unfold batch
  congr 1
  funext i
  rw [Star.edge,show (sampled L k t).input.pairs = t from pairs _ _ t]
  rfl

end
end GraphAlgorithms.Quantile
