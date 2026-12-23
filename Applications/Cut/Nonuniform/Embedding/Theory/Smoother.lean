import Applications.Cut.Nonuniform.Embedding.Theory.Local
import Applications.Cut.Nonuniform.Embedding.Theory.Cube
import Applications.Cut.Nonuniform.Embedding.Theory.Entropy
import Applications.Cut.Nonuniform.Embedding.Theory.Moments
import Applications.Cut.Nonuniform.Embedding.Theory.Radii

/-! A finite smoothing operator and its two estimates. -/
noncomputable section
open Finset
namespace SC

variable {I V : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {d : V → V → ℝ} {v : V → I → ℝ} {r : ℝ}

/-- A common grid. At most |V| different balls per center can occur. -/
structure Grid (V : Type) [Fintype V] [DecidableEq V] where
  m : ℕ
  pos : 0 < m
  sets : V → Fin m → Finset V
  ne : ∀ x i, (sets x i).Nonempty
  small : ∀ x, (univ.image (sets x)).card ≤ Fintype.card V

def midpoint (s : Finset V) (hs : s.Nonempty) (X : V → ℝ) :=
  (s.sup' hs X + s.inf' hs X) / 2

def smooth (d : V → V → ℝ) (r : ℝ) (g : Grid V) (f : V → ℝ) (x : V) :=
  av fun i => midpoint (g.sets x i) (g.ne x i) (fun z => mean (ball d z (4*r)) f)

def score (d : V → V → ℝ) (v : V → I → ℝ) (r : ℝ) (g : Grid V)
    (x : V) (ε : I → Bool) :=
  smooth d r g (fun w => proj (v w) ε) x

private theorem accuracy (hd : Valid d) (hv : ∀ x y, energy (v x - v y) = d x y)
    (hr : 0 < r) (g : Grid V)
    (hnear : ∀ x i z, z ∈ g.sets x i → d x z ≤ 2*r) (x : V) :
    av (fun ε => (score d v r g x ε - proj (v x) ε)^2) ≤ 12*r := by
  have : NeZero g.m := ⟨g.pos.ne'⟩
  let b z := bary (ball d z (4*r)) v
  let L (ε : I → Bool) (i : Fin g.m) :=
    midpoint (g.sets x i) (g.ne x i) (fun z => proj (b z - v x) ε)
  have hrep (ε : I → Bool) : score d v r g x ε - proj (v x) ε = av (L ε) := by
    have hc : proj (v x) ε = av (fun _ : Fin g.m => proj (v x) ε) := (av_const _).symm
    unfold score smooth
    rw [hc, ← av_sub]
    apply congrArg av
    funext i
    unfold L midpoint
    simp_rw [← proj_bary]
    exact mid_translate _ _ b _ _
  simp_rw [hrep]
  refine (av_mono fun ε => av_sq_le (L ε)).trans ?_
  rw [av_comm (fun ε i => L ε i ^ 2)]
  refine av_bound fun i => mid_error (g.sets x i) (g.ne x i) (fun z => b z - v x) r hr ?_
  intro z hz
  refine energy_bary (ball_ne hd z (by positivity)) v (v x) (6*r) ?_
  intro w hw
  rw [hv, hd.symm w x]
  linarith only [hd.tri x z w, hnear x i z hz, (in_ball _ _ _ _).mp hw]

private theorem envelope (hd : Valid d) (hv : ∀ x y, energy (v x - v y) = d x y)
    (hr : 0 < r) (x : V) :
    let B := ball d x r
    let Z := ball d x (3*r)
    let hz := ball_ne hd x (show 0 ≤ 3*r by positivity)
    let G := fun (ε : I → Bool) (w : V) => proj (v w) ε
    av (fun ε => (Z.sup' hz (fun z =>
      |mean (ball d z (4*r)) (G ε) - mean B (G ε)|))^2) ≤ 56*r*growth d x r := by
  dsimp only
  have hi := ball_ne hd x hr.le
  refine entropy (ball d x r) (ball d x (7*r)) (ball d x (3*r)) hi
    (ball_ne hd x (by positivity)) (fun z => ball d z (4*r)) ?_
    (fun ε w => proj (v w) ε) r hr ?_
  · intro z hz
    have hxz := (in_ball _ _ _ _).mp hz
    constructor
    · intro w hw
      apply (in_ball _ _ _ _).mpr
      linarith only [hd.tri z x w, hd.symm x z, hxz, (in_ball _ _ _ _).mp hw]
    · intro w hw
      apply (in_ball _ _ _ _).mpr
      linarith only [hd.tri x z w, hxz, (in_ball _ _ _ _).mp hw]
  · intro w hw
    have hh : energy (v w - bary (ball d x r) v) ≤ 14*r := by
      rw [energy_neg]
      apply energy_bary hi
      intro z hz
      rw [hv]
      linarith only [hd.tri z x w, hd.symm z x, (in_ball _ _ _ _).mp hw,
        (in_ball _ _ _ _).mp hz, hr]
    simpa only [proj_sub, proj_bary] using proj_exp _ r hr hh

private theorem slow_of_bound {Ω : Type} [Fintype Ω] {r h L : ℝ}
    (hr : 0 < r) (f U : Ω → ℝ)
    (hpt : ∀ ω, |f ω| ≤ 4*h*U ω/r)
    (hu : av (fun ω => (U ω)^2) ≤ 56*r*L) :
    r * av (fun ω => (f ω)^2) ≤ 896*h^2 * L := by
  have hsq (ω : Ω) : (f ω)^2 ≤ ((4*h/r)^2) * (U ω)^2 := by
    rw [← mul_pow, div_mul_eq_mul_div]
    exact sq_le_sq.mpr ((hpt ω).trans (le_abs_self _))
  have hb := av_mono hsq
  rw [av_mul] at hb
  calc
    _ ≤ r * ((4*h/r)^2 * (56*r*L)) := by
      exact mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _))) hr.le
    _ = _ := by field_simp; ring

/-- Both estimates hold on any prescribed grid with sufficiently small step. -/
theorem smooth_scale_on_grid (hd : Valid d) (hv : ∀ x y, energy (v x - v y) = d x y)
    (hr : 0 < r) {m : ℕ} (hm : 0 < m) (hmin : ∀ x y, 0 < d x y → r / m ≤ d x y) :
    ∃ g : Grid V, g.m = m ∧
      (∀ x i, g.sets x i = ball d x (r + (i.val : ℝ) * (r / m))) ∧
      AtScale d v r (score d v r g) := by
  obtain ⟨S, hs, heq, hc, hnear, shift⟩ := radii_on_grid hd hr hm hmin
  let g : Grid V := ⟨m, hm, S, hs, hc⟩
  refine ⟨g, rfl, heq, accuracy hd hv hr g hnear, ?_⟩
  intro x y hxy
  let G (ε : I → Bool) (w : V) := proj (v w) ε
  let B (ε : I → Bool) := mean (ball d x r) (G ε)
  let X (ε : I → Bool) (z : V) := mean (ball d z (4*r)) (G ε)
  let U (ε : I → Bool) := (ball d x (3*r)).sup' (ball_ne hd x (by positivity))
    (fun z => |X ε z - B ε|)
  refine slow_of_bound hr (fun ε => score d v r g x ε - score d v r g y ε)
    U ?_ (envelope hd hv hr x)
  intro ε
  exact shift (X ε) x y hxy (B ε) (U ε) (fun z hz =>
    le_sup' (fun w => |X ε w - B ε|) hz)

/-- The two estimates simultaneously hold for a single grid. -/
theorem smooth_scale (hd : Valid d) (hv : ∀ x y, energy (v x - v y) = d x y)
    (hr : 0 < r) : ∃ g : Grid V, AtScale d v r (score d v r g) := by
  let m := univ.sup (fun p : V × V => ⌈r / d p.1 p.2⌉₊) + 1
  have hm : 0 < m := Nat.succ_pos _
  obtain ⟨g, _, _, hg⟩ := smooth_scale_on_grid hd hv hr hm (grid_resolution d r)
  exact ⟨g, hg⟩

end SC
