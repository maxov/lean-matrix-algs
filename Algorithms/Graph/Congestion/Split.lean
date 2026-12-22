import Algorithms.Matrix.Order.Theory.Packed
import Algorithms.Graph.Congestion.Theory.Median
import Algorithms.Matrix.Order.WeightedSplit

/-! The mask written by the tournament program is exactly the selection
made by the weighted split of a game projection. -/
noncomputable section
namespace GraphAlgorithms.Congestion
open Finset MatrixAlgorithms MatrixAlgorithms.Tournament
variable {V : Type} [DecidableEq V] {W : Finset V} {d p : V → ℝ} {w : ℕ}

def selected (W L : Finset V) := COO.pack W (fun v => if v ∈ L then 1 else 0)

theorem split_pack (nn : ∀ v ∈ W, 0 ≤ d v) (pos : 0 < ∑ v ∈ W, d v) (p : V → ℝ) :
    splitMask (COO.pack W p) (COO.pack W d) = selected W (splitMeter W d p).1.2 := by
  let a := (Order.quantile p d W ((∑ v ∈ W, d v)/2)).1
  let l v := if p v < a then d v*(p v-a)^2 else 0
  let r v := if a < p v then d v*(p v-a)^2 else 0
  have center : lower (COO.pack W p) (COO.pack W d) = a := by
    rw [lower,COO.sum_pack]
    exact COO.quantile_pack W p d nn (half_pos pos) (by linarith)
  have sign : score (COO.pack W p) (COO.pack W d) a =
      (∑ v ∈ W, l v) - ∑ v ∈ W, r v := by
    rw [← Finset.sum_sub_distrib,← COO.sum_pack W]; rfl
  have defn : (splitMeter W d p).1.2 =
      if ∑ v ∈ W, r v ≤ ∑ v ∈ W, l v then W.filter (fun v => p v < a)
      else W.filter (fun v => a < p v) := by
    simp only [splitMeter,Prod.fst_sum,Prod.snd_sum]
    rfl
  funext i
  have mem := (W.equivFin.symm i).property
  rw [defn,splitMask]
  dsimp only
  rw [center,sign]
  split
  next h => simp [side,selected,COO.pack,mem,sub_neg,not_lt.mpr h]
  next h => simp [side,selected,COO.pack,mem,sub_neg,lt_of_not_ge h]

def SplitRun (W : Finset V) (d p : V → ℝ) (w j : ℕ) :=
  let xs := MatrixAlgorithms.Vector.pairEnc.encode ⟨W.card,COO.pack W d,COO.pack W p⟩
  let out := selected W (splitMeter W d p).1.2
  Cslib.GenericRAM.ExecutesSlice w (splitSides.program 0)
    (.initList (.inl 0) xs) (vectorEnc.encode (List.ofFn out)) j

theorem split_run (wide : 8 ≤ w) (room : 6*W.card+3 < 2^w)
    (nn : ∀ v ∈ W, 0 ≤ d v) (pos : 0 < ∑ v ∈ W, d v) (p : V → ℝ) :
    ∃ j, SplitRun W d p w j ∧ j ≤ splitTime W.card := by
  obtain ⟨j,run,le⟩ := split_program (d := COO.pack W d) wide room
    (fun i => nn _ (W.equivFin.symm i).property) (by rwa [COO.sum_pack]) (COO.pack W p)
  rw [split_pack nn pos] at run
  exact ⟨j,run,le⟩

end GraphAlgorithms.Congestion
