import Applications.Discrepancy.Projection.Theory.Columns.Basic

/-!
# Uniqueness of the direction returned by the ordered scan

A real matrix has at most one rational lift. Hence two certificates for the
same ordered data must use the same inputs to the deterministic column scan,
even when several columns pass. The prescribed binomial slopes fix the data
passed to that scan. This determines the entire branch at any state for which
a projected branch exists.
-/
namespace MatrixDiscrepancy
open Matrix
variable {ι κ δ γ : Type} [Fintype ι] [Fintype κ] [Fintype δ]

namespace RationalProjector

omit [Fintype ι] [Fintype κ] in
private theorem lift_inj {A B : Matrix ι κ ℚ}
    (h : A.map (Rat.castHom ℝ) = B.map (Rat.castHom ℝ)) : A = B :=
  Matrix.ext fun i j => Rat.cast_injective (α := ℝ) (congrArg (fun M => M i j) h)

/-- Any rational witnesses for the same ordered real inputs yield the same
output direction. This uses the return value of the scan itself. -/
theorem Scanned.unique {e : Fin (Fintype.card ι) ≃ ι} {f : Fin (Fintype.card κ) ≃ κ}
    {J : Matrix ι κ ℝ} {d : κ → ℝ} {E : Matrix κ κ ℝ} {u v : κ → ℝ}
    (hu : Scanned e f J d E u) (hv : Scanned e f J d E v) : u = v := by
  obtain ⟨A,b,R,i,w,hA,hb,hR,hs,_,hw⟩ := hu.2
  obtain ⟨A',b',R',j,w',hA',hb',hR',hs',_,hw'⟩ := hv.2
  have h₁ := lift_inj (hA.trans hA'.symm)
  have h₂ : b = b' := funext fun k => Rat.cast_injective (α := ℝ) ((hb k).trans (hb' k).symm)
  have h₃ := lift_inj (hR.trans hR'.symm)
  subst A' b' R'
  have he : w = w' := congrArg Prod.snd (Option.some.inj (congrArg Prod.fst (hs.symm.trans hs')))
  subst w'
  funext k
  obtain ⟨l,rfl⟩ := f.surjective k
  exact (hw l).symm.trans (hw' l)

end RationalProjector

/-- The two blocks are projections of the same uniquely determined vector. -/
theorem FromColumn.unique [DecidableEq ι]
    {e : Fin (Fintype.card ι) ≃ ι} {f : Fin (Fintype.card (ι ⊕ ι)) ≃ (ι ⊕ ι)}
    {p : ℕ} {Z : Matrix δ δ ℂ} {L : Matrix δ δ ℂ →ₗ[ℝ] ℝ} {X U : ι → Matrix δ δ ℂ}
    {ρ : ι → ℝ} {J : ((ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] (ι → ℝ)} {h u h' u' : ι → ℝ}
    (hv : FromColumn e f p Z L X U ρ J h u)
    (hv' : FromColumn e f p Z L X U ρ J h' u') : h = h' ∧ u = u' := by
  obtain ⟨v,hs,hh,hu⟩ := hv
  obtain ⟨v',hs',hh',hu'⟩ := hv'
  have he := hs.unique hs'
  subst v'
  exact ⟨hh.trans hh'.symm, hu.trans hu'.symm⟩

namespace Algorithm
variable [DecidableEq δ] {goal : γ → Prop} {p b n d r m : ℕ}

namespace State
variable {y : State δ goal p b} {v v' : y.Branch}

private theorem branch_ext (hX : v.X = v'.X) (hU : v.U = v'.U)
    (hh : v.h = v'.h) (hu : v.u = v'.u) : v = v' := by
  cases v
  cases v'
  cases hX
  cases hU
  cases hh
  cases hu
  rfl

/-- The grid fixes the slopes. The scan then fixes the two velocities.
All remaining branch fields are proofs. -/
theorem Projected.unique (hv : y.Projected m v) (hv' : y.Projected m v') : v = v' := by
  obtain ⟨hx,hu,_,hc⟩ := hv
  obtain ⟨hx',hu',_,hc'⟩ := hv'
  have hX : v.X = v'.X := funext fun i => (hx i).trans (hx' i).symm
  have hU : v.U = v'.U := funext fun i => (hu i).trans (hu' i).symm
  rw [← hX, ← hU] at hc'
  obtain ⟨hh,hvel⟩ := hc.unique hc'
  exact branch_ext hX hU hh hvel

theorem projected_unique (q : Budget δ p b) (hv : y.pot ≤ b) (hd : y.done = false)
    (s : y.RationalData m) :
    ∃! v, y.Projected m v := by
  obtain ⟨v,hv'⟩ := y.projected_exists q hv hd s
  exact ⟨v,hv',fun _ ht => ht.unique hv'⟩

end State

/-- On the search trajectory, every projected branch agrees with the branch
chosen by the algorithm, independently of any proofs used to construct it. -/
theorem Input.directions_unique (a : Input n d r)
    {y : a.Space} (hy : StepCount.Visited (a.searcher a.pickColumn) (limit n d) a.initial y)
    (hv : y.pot ≤ (limit n d:ℝ)) (hd : y.done = false) (v : y.Branch) :
    y.Projected (Input.degree n d r) v ↔ v = a.pickColumn y hv hd := by
  have hp := a.directions hy hv hd
  exact ⟨fun h => h.unique hp, fun he => he.symm ▸ hp⟩

end Algorithm
end MatrixDiscrepancy
