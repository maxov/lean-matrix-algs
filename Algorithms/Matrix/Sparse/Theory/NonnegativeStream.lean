import Algorithms.Matrix.Sparse.Theory.Stream

/-! For nonnegative sparse records, accumulating duplicate coordinates
can only increase an entry. Strictly positive records have exactly the
same support as their accumulated matrix. -/
noncomputable section
namespace MatrixAlgorithms.COO
variable {V W : Type} [DecidableEq V] [DecidableEq W]
    {A : Finset V} {B : Finset W} {xs : List (V × W × ℝ)}

theorem entry_le_total (nn : ∀ e ∈ xs, 0 ≤ e.2.2) {e} (h : e ∈ xs) :
    e.2.2 ≤ total xs e.1 e.2.1 := by
  apply List.single_le_sum
  · intro x hx
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
    split
    · exact nn _ hd
    exact le_rfl
  exact List.mem_map.mpr ⟨e,h,by simp⟩

theorem positive_support (pos : ∀ e ∈ xs, 0 < e.2.2) :
    (∀ u v, total xs u v ≠ 0 → u ∈ A ∧ v ∈ B) ↔ (∀ e ∈ xs, e.1 ∈ A ∧ e.2.1 ∈ B) := by
  constructor
  · intro h e he
    exact h _ _ ((pos e he).trans_le (entry_le_total (fun d hd => (pos d hd).le) he)).ne'
  intro h u v nz
  by_contra off
  apply nz
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
  exact ite_eq_right (by rintro ⟨rfl,rfl⟩; exact off (h d hd))

end MatrixAlgorithms.COO
