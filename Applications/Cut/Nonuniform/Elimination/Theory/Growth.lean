import Applications.Cut.Nonuniform.Elimination.Theory.Clear
import Applications.Cut.Nonuniform.Elimination.Theory.DetBound
import Applications.Cut.Nonuniform.Elimination.Theory.Minor

/-!
# Polynomial bit bounds for elimination

At every stage, a common nonzero multiplier sends all minors up to the
remaining order plus one to small fractions. It is the product of the
nonzero pivots already used. Bordering a minor with the next pivot proves
the induction step. The empty minor controls the multiplier, and the
one-entry minors control the entire current matrix.
-/
namespace SC
open Finset
variable {V : Type}

def minorBits (n b : ℕ) := (n+1 + (b*(n*n)+b)) * (n+1)

def Controlled (Q : V → V → ℚ) (m k : ℕ) : Prop :=
  ∃ u : ℚ, u ≠ 0 ∧ ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I ≤ m + 1 →
    ∀ r c : I → V, Small (u * (Matrix.of fun i j => Q (r i) (c j)).det) (2^k)

theorem controlled_start [Fintype V] (Q : V → V → ℚ) (b : ℕ)
    (h : ∀ i j, Small (Q i j) (2^b)) :
    Controlled Q (Fintype.card V) (minorBits (Fintype.card V) b) := by
  let n := Fintype.card V
  obtain ⟨D,A,hd,hd',he,ha⟩ := clear_entries Q b h
  refine ⟨1, one_ne_zero, ?_⟩
  intro I _ _ hm r c
  let N : Matrix I I ℤ := Matrix.of fun i j => A (r i) (c j)
  let M : Matrix I I ℚ := Matrix.of fun i j => Q (r i) (c j)
  have hN : (N.det : ℚ) = (D : ℚ) ^ Fintype.card I * M.det := by
    rw [Int.cast_det, ← Matrix.det_smul]
    congr 1
    ext i j
    exact he (r i) (c j)
  have hd0 : 0 < D^Fintype.card I := pow_pos hd _
  have eq : M.det = (N.det : ℚ) / ((↑(D^Fintype.card I : ℕ) : ℤ) : ℚ) := by
    rw [hN, Int.cast_natCast, Nat.cast_pow, mul_div_cancel_left₀ _ (by positivity)]
  rw [one_mul]
  change Small M.det _
  rw [eq]
  apply small_frac _ _ (by positivity) (integer_det_size N hm (fun i j => ha (r i) (c j)))
  rw [Int.natAbs_natCast]
  have hs : (2^(b*(n*n)))^Fintype.card I ≤ 2^(minorBits n b) := by
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul (by omega) hm
  exact (Nat.pow_le_pow_left hd' _).trans hs

variable {Q : V → V → ℚ} {k m : ℕ}

theorem Controlled.skip (h : Controlled Q (m+1) k) : Controlled Q m k := by
  obtain ⟨u,hu,hb⟩ := h
  exact ⟨u,hu,fun I _ _ hi => hb I (hi.trans (Nat.le_succ _))⟩

theorem Controlled.step (h : Controlled Q (m+1) k) (hs : ∀ x y, Q x y = Q y x)
    (p : V) (hp : Q p p ≠ 0) : Controlled (residual Q p) m k := by
  obtain ⟨u,hu,hb⟩ := h
  refine ⟨u * Q p p, mul_ne_zero hu hp, ?_⟩
  intro I _ _ hi r c
  have hcard : Fintype.card (Unit ⊕ I) ≤ (m+1)+1 := by
    rw [Fintype.card_sum, Fintype.card_unit]
    omega
  have ht := hb _ hcard (Sum.elim (fun _ => p) r) (Sum.elim (fun _ => p) c)
  rw [det_extend Q hs p hp r c, ← mul_assoc] at ht
  exact ht

theorem Controlled.entry (h : Controlled Q m k) (x y : V) : Small (Q x y) (2^k * 2^k) := by
  obtain ⟨u,hu,hb⟩ := h
  have h0 := hb Empty (by simp) Empty.elim Empty.elim
  rw [Matrix.det_isEmpty, mul_one] at h0
  have h1 := hb Unit (by simp) (fun _ => x) (fun _ => y)
  rw [Matrix.det_unique, Matrix.of_apply] at h1
  simpa only [mul_div_cancel_left₀ _ hu] using small_div h1 h0 hu

theorem Controlled.pivot (h : Controlled Q m k) (p : V) (hp : Q p p ≠ 0) :
    pivotDigits (Q p p) ≤ 2*k+1 := by
  have he := h.entry p p
  refine digits_of_small ⟨?_, ?_⟩
  · rw [← Rat.den_inv_of_ne_zero (inv_ne_zero hp), inv_inv]
    exact he.2
  · rw [Rat.den_inv_of_ne_zero hp]
    exact he.1

theorem pivot_growth (rows : List V) (h : Controlled Q rows.length k)
    (hs : ∀ x y, Q x y = Q y x) : maxPivotDigits rows Q ≤ 2*k+1 := by
  induction rows generalizing Q with
  | nil => simp [maxPivotDigits]
  | cons p rows ih =>
    rw [maxPivotDigits]
    split
    · exact ih h.skip hs
    · rename_i hp
      refine max_le (h.pivot p hp) (ih (h.step hs p hp) ?_)
      intro x y
      simp only [residual, hs x y, mul_comm (Q x p) (Q y p)]

/-- The number of rational coordinates is polynomial in input size. -/
theorem factor_polynomial [Fintype V] [LinearOrder V] (Q : V → V → ℚ)
    (hs : ∀ x y, Q x y = Q y x) (b : ℕ) (h : ∀ i j, Small (Q i j) (2^b)) :
    (factor Q).1 ≤ 3 * Fintype.card V * (2 * minorBits (Fintype.card V) b + 1) := by
  refine (factor_size Q).trans (Nat.mul_le_mul_left _ (pivot_growth _ ?_ hs))
  simpa only [length_sort, card_univ] using controlled_start Q b h

end SC
