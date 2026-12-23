import Applications.Cut.Nonuniform.Rounding.Theory.Repeat

/-! Process thresholds in vertex order. Comparing pairs lexicographically
retains the sweep's tie rule even if many vertices share a score. -/
namespace SC.Scores
open Finset

variable {n : ℕ} (C D : Fin n → Fin n → ℚ) (f : Fin n → ℚ)

abbrev Key := ℚ ×ₗ ℚ

def key (t : ℚ) : Key := toLex (rationalCutCost C (rationalAbove f t) /
  rationalCutCost D (rationalAbove f t),t)

def candidates (j : ℕ) : Finset Key :=
  (((univ.filter fun i : Fin n => i.val < j).image f).filter fun t =>
    0 < rationalCutCost D (rationalAbove f t)).image (key C D f)

def least (s : Finset Key) : Option Key :=
  if h : s.Nonempty then some (s.min' h) else none

def choose (old : Option Key) (a : Key) : Option Key :=
  match old with
  | none => some a
  | some b => some (min a b)

def next (old : Option Key) (t : ℚ) :=
  if 0 < rationalCutCost D (rationalAbove f t) then choose old (key C D f t) else old

theorem first : least (candidates C D f 0) = none := by simp [candidates,least]

theorem step (i : Fin n) :
    least (candidates C D f (i.val+1)) = next C D f (least (candidates C D f i.val)) (f i) := by
  have h : (univ.filter fun j : Fin n => j.val < i.val+1) =
      insert i (univ.filter fun j => j.val < i.val) := by
    ext j
    simp only [mem_insert,mem_filter,mem_univ,true_and,Fin.ext_iff]
    omega
  have ins (s : Finset Key) (a : Key) : least (insert a s) = choose (least s) a := by
    by_cases ne : s.Nonempty
    · simp [least,ne,choose]
    · rw [not_nonempty_iff_eq_empty.mp ne]
      simp [least,choose]
  unfold next candidates
  rw [h,image_insert,filter_insert]
  split <;> simp only [image_insert,ins]

theorem full : candidates C D f n = rationalCandidates C D f := by
  simp [candidates,rationalCandidates,rationalThresholds]
  rfl

def side (k : Option Key) : Finset (Fin n) :=
  match k with
  | none => ∅
  | some a => rationalAbove f (ofLex a).2

theorem side_eq : side f (least (candidates C D f n)) = rationalSweep C D f := by
  rw [full,rationalSweep,least]
  dsimp only
  split <;> rfl

theorem valid (k : Key) (h : least (candidates C D f n) = some k) :
    let S := rationalAbove f (ofLex k).2
    0 < rationalCutCost D S ∧ (ofLex k).1 = rationalCutCost C S / rationalCutCost D S := by
  rw [full,least] at h
  split at h
  · rename_i ne
    obtain rfl := Option.some.inj h
    obtain ⟨t,ht,e⟩ := mem_image.mp (min'_mem _ ne)
    rw [← e]
    exact ⟨(mem_filter.mp ht).2,rfl⟩
  contradiction

end SC.Scores
