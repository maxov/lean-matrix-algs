import Applications.Cut.Nonuniform.Solver.Binary.Select.Cost

/-!
# Binary implementation of a rational sweep

A threshold is selected when it has positive demand and wins every
comparison. Comparisons include the lower-threshold tie break. Repeated
scores are harmless and an empty candidate set returns all zeros.
-/
namespace SC.Solver.Select
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM
open scoped RatTable

def above (f : List ℚ) (q : ℚ) := f.map fun x => if q < x then (1 : ℚ) else 0

def positive (D : RatTable) (f : List ℚ) (q : ℚ) : Bool :=
  decide (0 < cost D (above f q))

def ratio (C D : RatTable) (f : List ℚ) (q : ℚ) : ℚ :=
  cost C (above f q) / cost D (above f q)

def precedes (C D : RatTable) (f : List ℚ) (q r : ℚ) : Bool :=
  decide (ratio C D f q < ratio C D f r) ||
    (decide (ratio C D f q = ratio C D f r) && decide (q ≤ r))

def wins (C D : RatTable) (f : List ℚ) (q : ℚ) : Bool :=
  positive D f q && f.all fun r => !positive D f r || precedes C D f q r

def sweep (C D : RatTable) (f : List ℚ) : List ℚ :=
  (f.find? (wins C D f)).elim (List.replicate f.length 0) (above f)

section Correctness
variable {n : ℕ} (C D : Fin n → Fin n → ℚ) (f : Fin n → ℚ)
local notation "T" => RowTable.ofMatrix (Matrix.of C)
local notation "U" => RowTable.ofMatrix (Matrix.of D)
local notation "F" => List.ofFn f

private def key (q : ℚ) : ℚ ×ₗ ℚ :=
  toLex (rationalCutCost C (rationalAbove f q) / rationalCutCost D (rationalAbove f q),q)

theorem above_eq (q : ℚ) :
    above F q = List.ofFn fun i => if i ∈ rationalAbove f q then (1:ℚ) else 0 := by
  simp [above,rationalAbove,List.map_ofFn,Function.comp_def]

private theorem wins_iff (q : ℚ) :
    wins T U F q = true ↔
      0 < rationalCutCost D (rationalAbove f q) ∧
      ∀ r ∈ F, 0 < rationalCutCost D (rationalAbove f r) → key C D f q ≤ key C D f r := by
  simp only [wins,positive,precedes,ratio,above_eq,cost_eq,List.all_eq_true,Bool.and_eq_true,
    Bool.or_eq_true,decide_eq_true_eq,show ∀ x : Bool, (!x) = true ↔ x = false by decide,decide_eq_false_iff_not,key,
    Prod.Lex.toLex_le_toLex,imp_iff_not_or]

private theorem mem_scores (q : ℚ) :
    q ∈ F ↔ q ∈ Finset.univ.image f := by simp

private theorem winner_mem {q : ℚ} (hm : q ∈ F) (hw : wins T U F q = true) :
    key C D f q ∈ rationalCandidates C D f := by
  exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr
    ⟨(mem_scores f q).mp hm,((wins_iff C D f q).mp hw).1⟩,rfl⟩

private theorem winner_le {q : ℚ} (hw : wins T U F q = true)
    {z : ℚ ×ₗ ℚ} (hz : z ∈ rationalCandidates C D f) : key C D f q ≤ z := by
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hr
  exact ((wins_iff C D f q).mp hw).2 r ((mem_scores f r).mpr hm) hp

private theorem exists_winner (h : (rationalCandidates C D f).Nonempty) :
    ∃ q ∈ F, wins T U F q = true := by
  obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp ((rationalCandidates C D f).min'_mem h)
  obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hq
  refine ⟨q,(mem_scores f q).mpr hm,(wins_iff C D f q).mpr ⟨hp,fun r hr hD => ?_⟩⟩
  change key C D f q = _ at eq
  rw [eq]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr
    ⟨(mem_scores f r).mp hr,hD⟩,rfl⟩)

theorem sweep_eq : sweep T U F =
    List.ofFn fun i => if i ∈ rationalSweep C D f then (1:ℚ) else 0 := by
  unfold sweep rationalSweep
  cases h : (F).find? (wins T U F) with
  | none =>
    have empty : ¬ (rationalCandidates C D f).Nonempty := by
      intro hn
      obtain ⟨q,hq,hw⟩ := exists_winner C D f hn
      simpa [hw] using List.find?_eq_none.mp h q hq
    simp [empty,List.ofFn_const]
  | some q =>
    have hw := List.find?_some h
    have hm := winner_mem C D f (List.mem_of_find?_eq_some h) hw
    have hn : (rationalCandidates C D f).Nonempty := ⟨_,hm⟩
    have eq := le_antisymm ((rationalCandidates C D f).min'_le _ hm)
      (winner_le C D f hw ((rationalCandidates C D f).min'_mem hn))
    simp only [Option.elim_some,dite_eq_left hn,eq]
    exact above_eq f q

end Correctness


section Complexity
attribute [local irreducible] RatTable.enc encRat
variable {α : Type} {e : α ↪ List Bool} {C D : α → RatTable} {f : α → List ℚ} {q r : α → ℚ}

@[fun_prop] theorem above_polyTime (hf : ComputableInPolyTime f e (encList encRat))
    (hq : ComputableInPolyTime q e encRat) :
    ComputableInPolyTime (fun a => above (f a) (q a)) e (encList encRat) := by
  polytime [above]

@[fun_prop] theorem positive_polyTime (hd : ComputableInPolyTime D e RatTable.enc)
    (hf : ComputableInPolyTime f e (encList encRat)) (hq : ComputableInPolyTime q e encRat) :
    ComputableInPolyTime (fun a => positive (D a) (f a) (q a)) e encBool := by
  polytime [positive]

@[fun_prop] theorem ratio_polyTime (hc : ComputableInPolyTime C e RatTable.enc)
    (hd : ComputableInPolyTime D e RatTable.enc)
    (hf : ComputableInPolyTime f e (encList encRat)) (hq : ComputableInPolyTime q e encRat) :
    ComputableInPolyTime (fun a => ratio (C a) (D a) (f a) (q a)) e encRat := by
  polytime [ratio]

@[fun_prop] theorem wins_polyTime (hc : ComputableInPolyTime C e RatTable.enc)
    (hd : ComputableInPolyTime D e RatTable.enc)
    (hf : ComputableInPolyTime f e (encList encRat)) (hq : ComputableInPolyTime q e encRat) :
    ComputableInPolyTime (fun a => wins (C a) (D a) (f a) (q a)) e encBool := by
  polytime [wins,precedes]

@[fun_prop] theorem sweep_polyTime (hc : ComputableInPolyTime C e RatTable.enc)
    (hd : ComputableInPolyTime D e RatTable.enc) (hf : ComputableInPolyTime f e (encList encRat)) :
    ComputableInPolyTime (fun a => sweep (C a) (D a) (f a)) e (encList encRat) := by
  polytime [sweep]

end Complexity

end SC.Solver.Select
