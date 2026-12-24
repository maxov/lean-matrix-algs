module

public import Algorithms.Solvers.Ellipsoid.Theory.Gap
public import Algorithms.Solvers.Ellipsoid.Theory.Complete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Weak separation from weak optimization, using a search over the
unit ball instead of taking polars. Works also for the empty set and
for lower-dimensional or nonclosed convex sets. -/
@[expose] public section
namespace MatrixAlgorithms.Ellipsoid
variable {d b N : ℕ} {K : (Fin d → ℝ) → Prop} {opt : Oracle d}
    {R ρ ε : ℝ} {δ : ℚ} {y a : Fin d → ℚ}

/-- A separating answer strictly separates the δ-inner region, even
when a larger output tolerance is requested. -/
theorem separate_cut (hd : 0 < d) (dp : 0 < δ) (good : WeakOptimization opt K δ)
    (answer : separate opt δ N y = some a) :
    UnitNormal a ∧ ∀ x, Inner K δ x → embed a ⬝ᵥ (x-embed y) < 0 := by
  obtain ⟨v,hit,rfl⟩ := Option.map_eq_some_iff.mp answer
  exact ⟨normalize_unit hd _,normalOracle_accept dp good (solve_sound hit)⟩

theorem separate_near (hd : 0 < d) (dp : 0 < δ) (good : WeakOptimization opt K δ)
    (ep : 0 < ε) (rp : 0 ≤ R) (conv : Convex ℝ {x | K x}) (outer : OuterBound K R)
    (p : 0 < ρ) (small : 2*ρ ≤ 1) (loss : 3*δ + 2*ρ*(R+ε) ≤ ε)
    (scale : (1:ℝ) ≤ 2^b * ρ) (budget : iterations d b ≤ N)
    (accept : separate opt δ N y = none) : Near K ε (embed y) := by
  by_contra far
  obtain ⟨v,inside⟩ := gap_ball ep rp conv outer far p small loss
  have miss : solve (normalOracle opt δ y) 1 N = none := by simpa [separate] using accept
  apply solve_no_ball hd (by norm_num : (0:ℚ)<1) p (by simpa using scale : ((1:ℚ):ℝ) ≤ 2^b*ρ)
    (normalOracle_separates dp good y) budget miss
  exact ⟨v,fun z hz => ⟨inside z hz,by simpa using (inside z hz).1⟩⟩

theorem separate_weak (hd : 0 < d) (dp : 0 < δ) (good : WeakOptimization opt K δ)
    (ep : 0 < ε) (rp : 0 ≤ R) (conv : Convex ℝ {x | K x}) (outer : OuterBound K R)
    (p : 0 < ρ) (small : 2*ρ ≤ 1) (loss : 3*δ + 2*ρ*(R+ε) ≤ ε)
    (scale : (1:ℝ) ≤ 2^b * ρ) (budget : iterations d b ≤ N) :
    WeakSeparation (separate opt δ N) K ε := by
  intro y
  cases answer : separate opt δ N y with
  | none => exact separate_near hd dp good ep rp conv outer p small loss scale budget answer
  | some a =>
    obtain ⟨unit,cut⟩ := separate_cut hd dp good answer
    have dpos := Rat.cast_pos (K := ℝ) |>.mpr dp
    have le : (δ:ℝ) ≤ ε := by linarith [show 0 ≤ 2*ρ*(R+ε) by positivity]
    exact ⟨unit,fun x hx => (cut x (hx.shrink dpos.le le)).le.trans ep.le⟩

/-- A single optimizer at accuracy ε/6 answers separation requests at
accuracy ε, with a query budget independent of the query point. -/
theorem separate_sixth (hd : 0 < d) (rp : 0 ≤ R) (conv : Convex ℝ {x | K x})
    (outer : OuterBound K R) {ε : ℚ} (ep : 0 < ε)
    (good : WeakOptimization opt K ((ε/6 : ℚ):ℝ))
    (scale : 4*(R+ε) ≤ 2^b * (ε:ℝ)) :
    WeakSeparation (separate opt (ε/6) (iterations d b)) K ε := by
  have pos := Rat.cast_pos (K := ℝ) |>.mpr ep
  have h : 0 < R+ε := by positivity
  apply separate_weak hd (by positivity) good pos rp conv outer
    (by positivity : 0 < (ε:ℝ)/(4*(R+ε))) _ _ _ le_rfl
  · field_simp
    linarith
  · push_cast
    field_simp
    linarith
  · field_simp
    linarith only [scale]

end MatrixAlgorithms.Ellipsoid
