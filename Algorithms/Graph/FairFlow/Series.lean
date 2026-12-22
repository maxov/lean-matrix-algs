import Algorithms.Graph.FairFlow.Refine

/-! All refinement stages and the final probe share a fixed workspace. The outer counter survives a probe that exits early. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}
variable {u v : V} {S : Finset V} {r b : ℝ} {p : V → ℝ}

variable {δ : ℝ} {M L : ℕ}

def refine : Workspace.Program := counted 62 38 63 refineStep

def refineSpace (G : Network V E) (C : I → Finset V) (a : ℕ) :=
  1+((64+32*a)+(refineStepSpace G C a+1+2))

theorem refine_spec (h : Stage G C T w a u v (G.seed C u v Finset.univ.toList) δ 0 s)
    (vol : 0 < ∑ e, G.cap e) (limit : get s 62 = .inr (M : ℝ)) :
    ∃ t, Clock.Checked w refine s t (refineTime G C T M) (refineSpace G C a) ∧
      Stage G C T w a u v (G.refineCut C u v T δ M) δ M t ∧
      Reserved a s t 47 17 ∧ get t 61 = get s 61 ∧ get t 62 = get s 62 := by
  let J i t := Stage G C T w a u v (G.refineCut C u v T δ i) δ i t ∧
    Reserved a s t 47 17 ∧ get t 61 = get s 61 ∧ get t 62 = get s 62
  apply checked_counted (a := a) (B := refineStepSpace G C a) 62 38 63 J
    ⟨h,(Before.refl s 17).reserved _,rfl,rfl⟩
    (fun _ _ z => ⟨z.2.2.2.trans limit,z.1.one⟩)
    (fun _ _ z x => ⟨z.1.tick x,z.2.1.set (by decide) x,
      (get_other _ _ (by decide)).trans z.2.2.1,(get_other _ _ (by decide)).trans z.2.2.2⟩)
  intro i d z _ idx
  obtain ⟨t,run,next,fr⟩ := refineStep_spec z.1 vol idx
  exact ⟨t,run,⟨next,z.2.1.trans fr.toReserved,(fr.upper _ (by decide)).trans z.2.2.1,
    (fr.upper _ (by decide)).trans z.2.2.2⟩,fr.upper _ (by decide),fr.high⟩

def series : Workspace.Program := .seq refine (ask 62 38)

def seriesSpace (G : Network V E) (C : I → Finset V) (a : ℕ) :=
  refineSpace G C a+(6+probeSpace G C a)

theorem series_spec (h : Stage G C T w a u v (G.seed C u v Finset.univ.toList) δ 0 s)
    (vol : 0 < ∑ e, G.cap e) (limit : get s 62 = .inr (M : ℝ)) :
    let S := G.refineCut C u v T δ M
    ∃ t, Clock.Checked w series s t (seriesTime G C T M) (seriesSpace G C a) ∧
      Reserved a s t 47 17 ∧ get t 61 = get s 61 ∧ get t 51 = .inr (2*δ) ∧
      Market G C T w a u v S (target δ M) (G.allowance M) t ∧
      outcome a t (G.probe C u v S (target δ M) (G.allowance M) (le_max_left _ _) T) := by
  intro S
  obtain ⟨d,loop,k,e,l,m⟩ := refine_spec h vol limit
  obtain ⟨t,run,fr,st,market,res⟩ := ask_spec k (m.trans limit) k.one (by decide)
    (by unfold allowance; positivity)
  rw [mul_one] at market res
  exact ⟨t,loop.seq run,e.trans (fr.toReserved.shrink le_rfl (by decide)),
    (fr.upper _ (by decide)).trans l,st.dec,market,res⟩

end GraphAlgorithms.Congestion.Network.Balance
