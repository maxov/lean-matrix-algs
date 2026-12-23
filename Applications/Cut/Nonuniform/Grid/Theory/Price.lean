import Applications.Cut.Nonuniform.Reduction.Theory.Fast

/-! Divide the contribution of a ball evenly among vertices that enter
together. This removes the need to enumerate or store a family of sets. -/
namespace SC.Compressed
open Finset
variable {n : ℕ} (k : Fin n → ℕ) (m : ℕ) (X : Fin n → ℚ)

def count (i : Fin n) := (univ.filter fun j => k j = k i).card

def price (i : Fin n) : ℚ :=
  if k i < m then
    let B := gridSet k (k i)
    ((gridStop k m B - k i : ℕ) : ℚ) / m * rationalMidpoint B X / count k i
  else 0

theorem count_pos (i : Fin n) : 0 < count k i :=
  card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem last (i : Fin n) : (gridSet k (k i)).sup k = k i := by
  apply le_antisymm
  · exact Finset.sup_le_iff.mpr fun j hj => mem_gridSet.mp hj
  · exact le_sup (f := k) (mem_gridSet.mpr le_rfl)

theorem stop_ge (i : Fin n) (hi : k i < m) : k i ≤ gridStop k m (gridSet k (k i)) := by
  apply le_of_lt
  exact lt_gridStop.mpr ⟨hi,fun z hz => lt_of_not_ge (mt mem_gridSet.mpr hz)⟩

theorem compressed :
    ∑ i, price k m X i =
    ∑ B ∈ gridSupport k m, ((gridStop k m B - B.sup k : ℕ) : ℚ) / m * rationalMidpoint B X := by
  let L := univ.filter fun i => k i < m
  let B (i : Fin n) := gridSet k (k i)
  have maps : ∀ i ∈ L, B i ∈ gridSupport k m := fun i hi => mem_image_of_mem B hi
  rw [← sum_subset (s₁ := L) (subset_univ _) (fun i _ no => by
    rw [price,ite_eq_right (by simpa [L] using no)]),← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl ?_
  intro A hA
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hA
  have small := (mem_filter.mp hi).2
  have eq : (L.filter fun j => B j = B i) = (univ.filter fun j => k j = k i) := by
    ext j
    simp only [L,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨_,e⟩
      exact (last k j).symm.trans ((congrArg (fun S : Finset (Fin n) => S.sup k) e).trans (last k i))
    · intro e
      exact ⟨e.trans_lt small,by simp [B,e]⟩
  change (∑ j ∈ L.filter fun j => B j = B i, price k m X j) = _
  rw [eq,last]
  have same (j : Fin n) (hj : j ∈ univ.filter fun j => k j = k i) :
      price k m X j = price k m X i := by
    simp only [price,count,(mem_filter.mp hj).2]
  rw [sum_congr rfl same,sum_const,nsmul_eq_mul,price,ite_eq_left small]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (count_pos k i).ne')

theorem fast (d : Fin n → Fin n → ℚ) (r : ℚ) (v : Fin n → ℚ) (x : Fin n) :
    ∑ i, price (fastIndex d x r m) m (fun z => rationalMean (fastInner d z r) v) i =
      fastScore d r m v x := compressed ..

end SC.Compressed
