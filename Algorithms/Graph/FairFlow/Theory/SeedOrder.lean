import Algorithms.Graph.FairFlow.Theory.Seed
import Algorithms.Graph.FairFlow.Theory.Matrices
import Algorithms.Matrix.Order.Theory.Argmin

/-! Stable minimization for the initial cut. The singleton is first,
then the test rows in reverse order. Give nonseparating rows a score
strictly above the total capacity. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms MatrixAlgorithms.Order RAMLib.Sequence
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {I : Type} (G : Network V E) (C : I → Finset V) (s t : V)

def seedCandidate : Option I → Finset V
  | none => {s}
  | some i => C i

def grade (i : Option I) :=
  let A := seedCandidate C s i
  if (s ∈ A ↔ t ∈ A) then (∑ e, G.cap e)+1 else G.cut A

omit [Fintype V] in
theorem first_grade (ne : s ≠ t) : G.grade C s t none = G.cut {s} := by
  simp [grade,seedCandidate,ne.symm]

theorem seed_fold (xs : List I) :
    let first := (none,G.cut {s})
    let rows := xs.reverse.map (fun i => (some i,G.grade C s t (some i)))
    rows.foldl lower first = (pickSeed C s t (fun i => G.cut (C i)) (G.cut {s}) xs).1 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have spec := G.pickSeed_spec C s t xs
    dsimp only at ih spec ⊢
    rw [List.reverse_cons,List.map_append,List.foldl_append,ih,pickSeed]
    generalize pickSeed C s t (fun i => G.cut (C i)) (G.cut {s}) xs = z at spec ⊢
    obtain ⟨⟨j,c⟩,m⟩ := z
    have le : c ≤ ∑ e, G.cap e := spec.2.1.le.trans (G.cut_total _)
    simp only [List.map_singleton,List.foldl_cons,List.foldl_nil,lower,grade,seedCandidate]
    by_cases same : s ∈ C i ↔ t ∈ C i
    · simp [same,le.trans (le_add_of_nonneg_right zero_le_one)]
    simp [same,apply_ite Prod.fst]

theorem zero_seed (G : Network V E) (C : I → Finset V) (u v : V)
    (zero : (∑ i, G.cap i) ≤ 0) (xs : List I) :
    G.seed C u v xs = {u} := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [seed,ih]
    exact ite_eq_left (.inr (((G.cut_total _).trans zero).trans (G.cut_nonneg _)))

variable [Fintype I]

def options (I : Type) [Fintype I] : List (Option I) :=
  none :: (univ : Finset I).toList.reverse.map some

theorem options_length : (options I).length = Fintype.card (Option I) := by simp [options]

def rowAt (i : Fin (Fintype.card (Option I))) := (options I).get (i.cast options_length.symm)

theorem rowAt_list : List.ofFn (rowAt (I := I)) = options I := by
  apply List.ext_getElem
  · simp [options_length]
  intro i hi h
  rw [List.getElem_ofFn]; rfl

theorem options_pos : 0 < Fintype.card (Option I) := by simp

def firstRow := firstMin (G.grade C s t ∘ rowAt) options_pos

theorem firstRow_seed (ne : s ≠ t) :
    readSeed C s (rowAt (G.firstRow C s t)) = G.seed C s t univ.toList := by
  rw [firstRow,firstMin_map options_pos rowAt (G.grade C s t),rowAt_list,options,List.map_cons,List.map_map]
  have zero : rowAt (I := I) ⟨0,options_pos⟩ = none := rfl
  rw [zero,G.first_grade C s t ne,List.foldl_cons,show
    lower (none,G.cut {s}) (none,G.cut {s}) = ((none,G.cut {s}) : Option I × ℝ) by
      simp [lower]]
  have eq := G.seed_fold C s t univ.toList
  dsimp only [Function.comp] at eq ⊢
  erw [eq]
  exact (G.pickSeed_spec C s t univ.toList).1

omit [Fintype V] in
theorem firstRow_diff (ne : s ≠ t) :
    let A := seedCandidate C s (rowAt (G.firstRow C s t))
    ¬ (s ∈ A ↔ t ∈ A) := by
  have le := firstMin_le (G.grade C s t ∘ rowAt) options_pos ⟨0,options_pos⟩
  change G.grade C s t (rowAt (G.firstRow C s t)) ≤ G.grade C s t none at le
  rw [G.first_grade C s t ne] at le
  intro A bad
  rw [grade,ite_eq_left bad] at le
  exact (lt_add_one _).not_ge (le.trans (G.cut_total _))

end GraphAlgorithms.Congestion.Network
