import Algorithms.Graph.FairFlow.FinalDemand

/-! Compute the correction scale and its inverse from twice the tolerance. Apply the final normalization to the difference between the saved flow and the correction. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}
variable {u v : V} {S : Finset V} {r b : ℝ} {p : V → ℝ}

variable {δ : ℝ} {M L : ℕ}

def scales : Workspace.Program :=
  .seq (addTo 60 42 38) <| .seq (mulTo 60 42 60) <| .seq (divTo 60 51 60) (divTo 56 38 60)

theorem scales_spec (h : Inputs G C T w a s) (double : get s 51 = .inr (2*δ))
    (two : get s 42 = .inr 2) (hd : 0 < δ) :
    ∃ t, Exec w scales s t 4 ∧ Inputs G C T w a t ∧ get t 60 = .inr (δ/3) ∧
      get t 56 = .inr (δ/3)⁻¹ ∧ t.mem = s.mem ∧
      ∀ j : Slot, j ≠ 56 → j ≠ 60 → get t j = get s j := by
  have one := addTo_spec w 60 two h.one
  have mul := mulTo_spec w 60 ((get_other _ (2+1) (by decide : (42:Slot) ≠ 60)).trans two)
    (get_put s 60 (2+1))
  let d := put (put s 60 (2+1)) 60 (2*(2+1))
  have z : get d 51 = .inr (2*δ) := double
  have div := divTo_spec w 60 z (get_put ..) (by norm_num)
  rw [show 2*δ/(2*(2+1)) = δ/3 by ring] at div
  have inv := divTo_spec w 56 (show get (put d 60 (δ/3)) 38 = .inr 1 from h.one)
    (get_put ..) (by positivity)
  rw [one_div] at inv
  refine ⟨_,one.seq (mul.seq (div.seq inv)),
    (((h.put_field (by decide) _).put_field (by decide) _).put_field
      (by decide) _).put_field (by decide) _,(get_other _ _ (by decide)).trans (get_put ..),
      get_put ..,rfl,?_⟩
  intro j lo hi
  unfold d
  rw [get_other _ _ lo,get_other _ _ hi,get_other _ _ hi,get_other _ _ hi]

def normalizeFlow : Workspace.Program :=
  .seq (mulTo 51 41 51) <| .seq (addTo 51 38 51) <| .seq (divTo 51 38 51)
    (zip 35 51 37 19 6 19 scaledDiff)

theorem normalizeFlow_spec (h : Inputs G C T w a s) (double : get s 51 = .inr (2*δ))
    (half : get s 41 = .inr (1/2)) (hd : 0 < δ)
    (flow : Stored a s 19 (COO.flatten f)) (corr : Stored a s 6 (COO.flatten g)) :
    ∃ t, ExecWithin w normalizeFlow s t (13+11*Fintype.card E) ∧ Band a s t 51 51 19 ∧
      Stored a t 19 (COO.flatten (corrected f g δ)) := by
  have mul := mulTo_spec w 51 half double
  rw [show 1/2*(2*δ) = δ by ring] at mul
  have e := ((Before.refl (a := a) s 20).band 51 51).set le_rfl le_rfl δ
  have add := addTo_spec w 51 ((e.regs _ (by decide)).trans h.one) (get_put ..)
  have l := e.set le_rfl le_rfl (1+δ)
  have inv := divTo_spec w 51 ((l.regs _ (by decide)).trans h.one) (get_put ..) (by positivity)
  rw [one_div] at inv
  have k := l.set le_rfl le_rfl (1+δ)⁻¹
  have m := h.band k (by decide) (by decide)
  obtain ⟨t,run,out,fr⟩ := zip_spec (k := 19) (v := COO.flatten (corrected f g δ))
    (scaledDiff_spec (1+δ)⁻¹ _) m.ready m.edges (k.vector flow (by decide))
    (k.vector corr (by decide)) (get_put ..) m.zero rfl
  exact ⟨t,(mul.within.seq (add.within.seq (inv.within.seq run))).mono (by omega),
    (k.relax le_rfl le_rfl (by decide)).write fr le_rfl,out⟩

end GraphAlgorithms.Congestion.Network.Balance
