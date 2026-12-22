import Algorithms.Foundations.Probability.Weighted
import Algorithms.Foundations.Probability.Stream
import Algorithms.Laplacian.Elimination.Theory.Incidence.ScanTail

/-! A word for the pivot and two words for each replacement edge.
The transfer bound is uniform over all possible positive live weights. -/
namespace GraphAlgorithms.Elim.Incidence.Discrete
open RAMLib.Random
open MatrixAlgorithms (Vec)
noncomputable section
variable {n d q R : ℕ}

def ticket (z : Fin R) : Ticket := ⟨_,unit z⟩
def pivot (q : ℕ) (z : Fin R) : Fin (q+1) := Pool.slot (point z) (unit z)

theorem pivot_law (q : ℕ) (pos : 0 < R) :
    Covers (pivot (R := R) q) (fun _ => 1/(q+1:ℕ)) ((q+1:ℕ)*(2/(R:ℝ))) := by
  have h := (uniform (Nat.succ_pos q)).covers pos
  simp only [uniform_width,Fintype.card_fin] at h
  exact h

def batchInput (w : Vec d) (hw : ∀ i, 0 < w i) (z : Fin d → Pair R) : Quantile.Input :=
  ⟨d,w,fun i => point (z i).1,fun i => point (z i).2,hw,
    fun _ => unit _,fun _ => unit _⟩

theorem batch_law (w : Vec d) (hw : ∀ i, 0 < w i) (pos : 0 < R) :
    Covers (fun z : Fin d → Pair R => (batchInput w hw z).pairs) (prob w)
      (d * (d * (2/(R:ℝ)) + d * (2/(R:ℝ)))) := by
  rcases d with _|d
  · let f := fun z : Fin 0 → Pair R => (batchInput w hw z).pairs
    refine ⟨RAMLib.Random.mass f, RAMLib.Random.mass_nonneg _,fun _ => le_rfl,?_,?_⟩
    · intro i
      have eq : ∀ z, f z = i := fun _ => funext fun j => Fin.elim0 j
      have : NeZero R := ⟨pos.ne'⟩
      simp [RAMLib.Random.mass,eq,prob]
    have : NeZero R := ⟨pos.ne'⟩
    rw [RAMLib.Random.mass_sum]; simp
  have hd := Nat.succ_pos d
  have tot := CliqueSample.total_pos w hd hw
  let P := weighted w (fun i => (hw i).le) tot
  let U := weighted (fun _ : Fin (d+1) => (1:ℝ)) (fun _ => zero_le_one)
    (by simp; positivity)
  let g (a : Pair R) := (P.draw a.1,U.draw a.2)
  have eq : (fun z : Fin (d+1) → Pair R => (batchInput w hw z).pairs) =
      (fun z => g ∘ z) := by
    funext z i
    apply Prod.ext
    · apply ((batchInput w hw z).pick_iff false i _).mpr
      have e := (P.correct ⟨_,unit (z i).1⟩ (P.draw (z i).1)).mp rfl
      change Quantile.InBin w (point (z i).1) (P.draw (z i).1)
      rw [Quantile.InBin,Quantile.last]
      exact ⟨(div_le_iff₀ tot).mp e.1,(lt_div_iff₀ tot).mp e.2⟩
    apply ((batchInput w hw z).pick_iff true i _).mpr
    have e := (U.correct ⟨_,unit (z i).2⟩ (U.draw (z i).2)).mp rfl
    have ones := CliqueSample.total_pos (fun _ : Fin (d+1) => 1) hd (fun _ => one_pos)
    change Quantile.InBin (fun _ : Fin (d+1) => 1) (point (z i).2) (U.draw (z i).2)
    rw [Quantile.InBin,Quantile.last]
    exact ⟨(div_le_iff₀ ones).mp e.1,(lt_div_iff₀ ones).mp e.2⟩
  rw [eq]
  have h := ((P.covers pos).pair (U.covers pos) (by positivity)
    (by positivity)).batch (d := d+1) (by positivity)
  have norm (i : Pair (d+1)) :
      (P.bin i.1).width * (U.bin i.2).width = CliqueSample.mass w i.1 i.2 := by
    simp [P,U,weighted_width,CliqueSample.mass,CliqueSample.total,div_eq_mul_inv]
  simp only [norm,Fintype.card_fin] at h
  exact h

end
end GraphAlgorithms.Elim.Incidence.Discrete
