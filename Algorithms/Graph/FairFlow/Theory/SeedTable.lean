import Algorithms.Graph.FairFlow.Theory.SeedOrder
import Algorithms.Matrix.Sparse.Theory.Select

/-! Two products with a sparse membership matrix compute terminal
differences for all rows and recover the winning cut. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms MatrixAlgorithms.Order Matrix
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {I : Type} [Fintype I] (G : Network V E) (C : I → Finset V) (s t : V)

def seedRow (j : Option I) := seedCandidate C s (rowAt (Fintype.equivFin _ j))
def seedTable := COO.system (seedRow C s) (fun _ => 1)
def seedPart := seedCandidate C s ∘ (rowAt (I := I))
def seedCosts := G.cut ∘ seedPart C s
def polarity (A : Finset V) : ℝ := (if s ∈ A then 1 else 0)-(if t ∈ A then 1 else 0)
def signs := polarity s t ∘ seedPart C s

omit [DecidableEq V] [Fintype V] in
theorem seed_size :
    Fintype.card ((i : Option I) × ↥(seedRow C s i)) = 1+testEntries C := by
  rw [COO.system_size]
  unfold seedRow
  rw [← (Fintype.equivFin (Option I)).symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  have eq := congrArg (fun l => (l.map (fun j => (seedCandidate C s j).card)).sum) (rowAt_list (I := I))
  rw [List.map_ofFn,List.sum_ofFn] at eq
  erw [eq]
  simp [options,seedCandidate,List.map_map,Function.comp_def,testEntries]

theorem seed_signs :
    (seedTable C s).matrix *ᵥ COO.flatten (pair s t 1) = signs C s t := by
  rw [seedTable,COO.system_mul]
  funext i
  simp [COO.flatten,pair_sum,seedRow,signs,polarity,seedPart]

omit [Fintype V] in
theorem seed_grades :
    (fun i => if signs C s t i = 0 then (∑ e, G.cap e)+1 else G.seedCosts C s i) =
      G.grade C s t ∘ rowAt := by
  funext i
  simp only [signs,polarity,seedCosts,seedPart,Function.comp_apply,grade]
  by_cases h : s ∈ seedCandidate C s (rowAt i) <;>
    by_cases k : t ∈ seedCandidate C s (rowAt i) <;> norm_num [h,k]

theorem seed_extract (j : Fin (Fintype.card (Option I))) :
    (seedTable C s).matrixᵀ *ᵥ spike j =
      COO.flatten (fun v => if v ∈ seedPart C s j then 1 else 0) := by
  rw [seedTable,COO.system_spike]
  simp [seedRow,seedPart]

theorem seed_orient (ne : s ≠ t) (v : V) :
    let j := G.firstRow C s t
    let x : ℝ := if v ∈ seedPart C s j then 1 else 0
    (if signs C s t j < 0 then 1-x else x) =
      if v ∈ G.seed C s t univ.toList then 1 else 0 := by
  have diff := G.firstRow_diff C s t ne
  rw [← G.firstRow_seed C s t ne]
  suffices ∀ z, ¬ (s ∈ seedCandidate C s z ↔ t ∈ seedCandidate C s z) →
      let x : ℝ := if v ∈ seedCandidate C s z then 1 else 0
      (if polarity s t (seedCandidate C s z) < 0 then 1-x else x) =
        if v ∈ readSeed C s z then 1 else 0 from this _ diff
  intro z diff
  simp only [polarity]
  cases z with
  | none => simp [seedCandidate,readSeed,ne.symm]
  | some i =>
    simp only [seedCandidate,readSeed] at diff ⊢
    by_cases m : s ∈ C i
    · simp [m,show t ∉ C i from fun n => diff (iff_of_true m n)]
    have n : t ∈ C i := by by_contra h; exact diff (iff_of_false m h)
    by_cases p : v ∈ C i <;> simp [m,n,p]

end GraphAlgorithms.Congestion.Network
