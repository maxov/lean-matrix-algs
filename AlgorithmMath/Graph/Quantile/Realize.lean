import AlgorithmMath.Graph.Elimination.Star

/-! Interpret an array of exact indices in the existing star interface.
The representatives are used only to name the resulting edges. -/
namespace GraphAlgorithms.Quantile
open MatrixAlgorithms (Vec)
open Elim
noncomputable section
variable {n : ℕ}

def representative (w : Vec n) (i : Fin n) := cum w i.val / cum w n

theorem represents (w : Vec n) (hw : ∀ i, 0 < w i) (i : Fin n) :
    representative w i ∈ Set.Ico 0 1 ∧ InBin w (representative w i) i := by
  have pos : 0 < cum w n := by
    rw [last]; exact CliqueSample.total_pos w (Nat.zero_lt_of_lt i.isLt) hw
  have nn : 0 ≤ cum w i.val := (first w).ge.trans (mono w hw (Nat.zero_le _))
  have lt : cum w i.val < cum w (i.val+1) := by rw [succ]; exact lt_add_of_pos_right _ (hw i)
  unfold representative InBin
  rw [div_mul_cancel₀ _ pos.ne']
  exact ⟨⟨div_nonneg nn pos.le,(div_lt_one pos).mpr (lt.trans_le (mono w hw i.isLt))⟩,le_rfl,lt⟩

def realize (w : Vec n) (hw : ∀ i, 0 < w i) (t : Tape n) : Input :=
  ⟨n,w,fun i => representative w (t i).1,
    fun i => representative (fun _ : Fin n => 1) (t i).2,hw,
    fun i => (represents w hw (t i).1).1,fun i => (represents _ (fun _ => one_pos) (t i).2).1⟩

theorem pairs (w : Vec n) (hw : ∀ i, 0 < w i) (t : Tape n) : (realize w hw t).pairs = t := by
  funext i
  exact Prod.ext (((realize w hw t).pick_iff false i _).mpr (represents w hw (t i).1).2)
    (((realize w hw t).pick_iff true i _).mpr (represents _ (fun _ => one_pos) (t i).2).2)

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
