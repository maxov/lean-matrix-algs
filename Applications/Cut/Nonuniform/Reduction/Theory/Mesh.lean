import Applications.Cut.Nonuniform.Embedding.Theory.Smoother

/-!
The mesh size is computed directly from rational inputs. Its construction
examines the distance table, without enumerating the grid indices.
-/

open Finset
namespace SC

variable {V : Type} [Fintype V]

/-- Number of equally spaced radii. A zero distance contributes zero to
the maximum by the division convention in Lean. -/
def mesh (d : V → V → ℚ) (r : ℚ) : ℕ :=
  univ.sup (fun p : V × V => ⌈r / d p.1 p.2⌉₊) + 1

theorem mesh_pos (d : V → V → ℚ) (r : ℚ) : 0 < mesh d r :=
  Nat.succ_pos _

theorem mesh_step (d : V → V → ℚ) (r : ℚ) (x y : V) (h : 0 < d x y) :
    r / mesh d r ≤ d x y :=
  grid_resolution d r x y h

/-- The explicit rational mesh realizes the same real-valued estimates at
every positive rational scale. -/
theorem mesh_spec {I : Type} [DecidableEq V] [Fintype I] [DecidableEq I]
    (d : V → V → ℚ) (v : V → I → ℝ) (hd : Valid (fun x y => (d x y : ℝ)))
    (hv : ∀ x y, energy (v x - v y) = (d x y : ℝ)) (r : ℚ) (hr : 0 < r) :
    ∃ g : Grid V, g.m = mesh d r ∧
      (∀ x i, g.sets x i = ball (fun x y => (d x y : ℝ)) x
        ((r : ℝ) + (i.val : ℝ) * ((r : ℝ) / mesh d r))) ∧
      AtScale (fun x y => (d x y : ℝ)) v (r : ℝ)
        (score (fun x y => (d x y : ℝ)) v (r : ℝ) g) := by
  refine smooth_scale_on_grid hd hv (Rat.cast_pos.mpr hr) (mesh_pos d r) ?_
  intro x y h
  have ht := mesh_step d r x y (Rat.cast_pos.mp h)
  simpa only [Rat.cast_div, Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr ht

end SC
