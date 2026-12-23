import Applications.Cut.Nonuniform.Embedding.Theory.Radii

/-!
The frequency of a ball on a radius grid is the length of an integer
interval. Its endpoints and every distinct ball can be found by scanning
the vertices, even when the grid has many more points than vertices.
-/

noncomputable section
open Finset
namespace SC

variable {V : Type} [Fintype V]

/-- Vertices with entry index at most `i`. -/
def gridSet (k : V → ℕ) (i : ℕ) : Finset V :=
  univ.filter (fun z => k z ≤ i)

@[simp] theorem mem_gridSet {k : V → ℕ} {i : ℕ} {z : V} :
    z ∈ gridSet k i ↔ k z ≤ i := by
  simp [gridSet]

/-- Each nonempty set already occurs at the entry of its last vertex. -/
theorem grid_representative (k : V → ℕ) (i : ℕ) (hi : (gridSet k i).Nonempty) :
    ∃ z : V, k z ≤ i ∧ gridSet k (k z) = gridSet k i := by
  obtain ⟨z, hz, hmax⟩ := exists_max_image _ k hi
  have hzi := mem_gridSet.mp hz
  refine ⟨z, hzi, ?_⟩
  ext w
  exact ⟨fun hw => mem_gridSet.mpr ((mem_gridSet.mp hw).trans hzi),
    fun hw => mem_gridSet.mpr (hmax w hw)⟩

variable [DecidableEq V]

/-- The first excluded vertex enters at this index, or the grid ends. -/
def gridStop (k : V → ℕ) (m : ℕ) (B : Finset V) : ℕ :=
  (insert m (Bᶜ.image k)).min' (insert_nonempty ..)

theorem lt_gridStop {k : V → ℕ} {i m : ℕ} {B : Finset V} :
    i < gridStop k m B ↔ i < m ∧ ∀ z ∉ B, i < k z := by
  simp [gridStop, lt_min'_iff]

/-- Membership in the interval of indices giving exactly `B`. -/
theorem gridSet_eq_iff {k : V → ℕ} {m : ℕ} {B : Finset V} (i : Fin m) :
    gridSet k i.val = B ↔ i.val ∈ Ico (B.sup k) (gridStop k m B) := by
  rw [mem_Ico, Finset.sup_le_iff, lt_gridStop]
  constructor
  · rintro rfl
    exact ⟨fun _ hz => mem_gridSet.mp hz, i.isLt,
      fun _ hz => lt_of_not_ge (fun h => hz (mem_gridSet.mpr h))⟩
  · rintro ⟨hlo, _, hhi⟩
    ext z
    exact ⟨fun hz => Classical.byContradiction (fun h => (hhi z h).not_ge (mem_gridSet.mp hz)),
      fun hz => mem_gridSet.mpr (hlo z hz)⟩

/-- `B.sup k` is the largest index in `B`, with value zero when `B` is
empty. Truncated subtraction gives zero for sets skipped by the grid. -/
theorem grid_count (k : V → ℕ) (m : ℕ) (B : Finset V) :
    (univ.filter (fun i : Fin m => gridSet k i.val = B)).card =
      gridStop k m B - B.sup k := by
  rw [← Nat.card_Ico]
  refine card_bij (fun i _ => i.val)
    (fun i hi => (gridSet_eq_iff i).mp (mem_filter.mp hi).2)
    (fun _ _ _ _ h => Fin.ext h) ?_
  intro j hj
  have hjm := (lt_gridStop.mp (mem_Ico.mp hj).2).1
  exact ⟨⟨j, hjm⟩, mem_filter.mpr ⟨mem_univ _, (gridSet_eq_iff ⟨j, hjm⟩).mpr hj⟩, rfl⟩

/-- Enumerate distinct nonempty grid sets using at most one candidate
per vertex. The image removes duplicates, including simultaneous entries. -/
def gridSupport (k : V → ℕ) (m : ℕ) : Finset (Finset V) :=
  (univ.filter (fun z => k z < m)).image (fun z => gridSet k (k z))

theorem grid_support_eq (k : V → ℕ) (m : ℕ)
    (hne : ∀ i : Fin m, (gridSet k i.val).Nonempty) :
    univ.image (fun i : Fin m => gridSet k i.val) = gridSupport k m := by
  ext B
  constructor
  · intro hB
    obtain ⟨i, _, rfl⟩ := mem_image.mp hB
    obtain ⟨z, hz, heq⟩ := grid_representative k i.val (hne i)
    exact mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, hz.trans_lt i.isLt⟩, heq⟩
  · intro hB
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hB
    exact mem_image.mpr ⟨⟨k z, (mem_filter.mp hz).2⟩, mem_univ _, rfl⟩

/-- The first nonnegative grid index whose closed ball contains `z`. -/
def gridIndex (d : V → V → ℝ) (x : V) (r δ : ℝ) (z : V) : ℕ :=
  ⌈(d x z - r) / δ⌉₊

omit [Fintype V] [DecidableEq V] in
theorem gridIndex_le {d : V → V → ℝ} {x z : V} {r δ : ℝ} {i : ℕ} (hδ : 0 < δ) :
    gridIndex d x r δ z ≤ i ↔ d x z ≤ r + (i : ℝ) * δ := by
  rw [gridIndex, Nat.ceil_le, div_le_iff₀ hδ, sub_le_iff_le_add']

omit [DecidableEq V] in
theorem gridSet_ball (d : V → V → ℝ) (x : V) (r : ℝ) {δ : ℝ} (hδ : 0 < δ) (i : ℕ) :
    gridSet (gridIndex d x r δ) i = ball d x (r + (i : ℝ) * δ) := by
  ext z
  simp only [mem_gridSet, gridIndex_le hδ, ball, mem_filter, mem_univ, true_and]

/-- Exact radius average with no enumeration of the `m` grid positions
on the right-hand side. -/
theorem ball_grid_compress {d : V → V → ℝ} (hd : Valid d) (x : V) {r δ : ℝ}
    (hr : 0 ≤ r) (hδ : 0 < δ) (m : ℕ) (f : Finset V → ℝ) :
    av (fun i : Fin m => f (ball d x (r + (i.val : ℝ) * δ))) =
      let k := gridIndex d x r δ
      ∑ B ∈ gridSupport k m, ((gridStop k m B - B.sup k : ℕ) : ℝ) / m * f B := by
  let k := gridIndex d x r δ
  have hne (i : Fin m) : (gridSet k i.val).Nonempty := by
    refine ⟨x, mem_gridSet.mpr ((gridIndex_le hδ).mpr ?_)⟩
    rw [hd.self]
    positivity
  simp only [← gridSet_ball d x r hδ]
  rw [grid_compress (fun i : Fin m => gridSet k i.val) f, grid_support_eq k m hne]
  simp only [grid_count, k]

end SC
