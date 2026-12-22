import Algorithms.Graph.Congestion.Theory.Reindex
import Algorithms.Graph.FairFlow.Theory.Restore
import Algorithms.Graph.FairFlow.Construction

/-! A hierarchy with the all-demand guarantee supports every later
choice of terminals and accuracy. The checked machine returns a cut
and flow on the normalized graph. Restoring the capacity units and
zero edges yields an approximate maximum flow on the original graph. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
  {G : Network V E} {ps : List (V → V)} {b : ℕ} {K : ℝ}

omit [DecidableEq E] in
theorem owner_final (G : Network V E) (len : ps.length = b+1) (s : V) :
    (Balance.ownerCells (testsAt ps) s (finalLayers ps)).length <
      Balance.stride ((b+4)*G.regionSize univ+3) := by
  have pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
  have le := Nat.mul_le_mul_left (b+4)
    (show Fintype.card V+1 ≤ 2*(Fintype.card V+2*Fintype.card E) by omega)
  rw [Balance.owner_length,Fintype.card_fin,len,regionSize,records_total,Balance.stride]
  have h := Nat.mul_le_mul_right (Fintype.card V+1) (by omega : b+1+1 ≤ b+4)
  rw [mul_left_comm] at le
  omega

def FlowRun (G : Network V E) (ps : List (V → V)) (b : ℕ) (s t : V) (Y : ℕ) (ε : ℝ) :=
  let X := 2^56*b^7
  let N := (b+4)*G.regionSize univ+3
  Balance.LayoutRun G (testsAt ps) (finalLayers ps) N b (fairWidth b)
    (iterations b X Y) b (stages b Y) s t (1/(precision b Y : ℝ)) (1+ε)

/-- Solve in the numbering used to store the graph. Pull each flow back
to the original live edges before restoring units and zero slots. -/
def AllFlowsAlong (G : Network V E) (ps : List (V → V)) (π : Equiv.Perm ↥(live G.cap)) :=
  let A := G.normalized.reindex π
  let b := G.autoBits
  ∀ (s t : V), s ≠ t → ∀ (Y : ℕ), 0 < Y → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 1/ε ≤ Y →
    let z := A.fairAlgorithm (testsAt ps) s t b (2^56*b^7) Y
    let f := G.restore (z.2 ∘ π.symm)
    let q := G.sent z.1 f
    A.FlowRun ps b s t Y ε ∧ A.accepts s t (1+ε) z.1 z.2 = true ∧
      G.Fair s t (1+ε) z.1 f ∧ G.ApproxMax s t ε q f ∧ G.cut z.1 ≤ (1+ε)*q

abbrev AllFlows (G : Network V E) (ps : List (V → V)) :=
  G.AllFlowsAlong ps (Equiv.refl _)

theorem allFlowsAlong (G : Network V E) (π : Equiv.Perm ↥(live G.cap)) (len : ps.length = G.autoBits+1)
    (h : G.normalized.Approximates ps K) (qual : K ≤ 2^56*(G.autoBits:ℝ)^7) :
    G.AllFlowsAlong ps π := by
  let b := G.autoBits
  let A := G.normalized.reindex π
  have g := G.normalized_input.reindex π
  have quality : A.Approximates ps K := (reindex_approximates π).mpr h
  have pos : 0 < b := g.pos
  have dim := final_dimensions A (b := b) (ps := ps) (by
    rw [memberships_eq,card_univ,len])
  intro s t ne Y yp ε he hi inv z f q
  have fair : A.Fair s t (1+ε) z.1 z.2 :=
    quality.controls.fairAlgorithm ne g.ratio (by positivity : 0 < 2^56*b^7)
      (by simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using qual) yp he hi inv
  have orig := Fair.restore (G := G) ((reindex_fair π).mp fair)
  refine ⟨?_,(accepts_iff ..).mpr fair,orig,orig.sent he.le⟩
  exact Balance.layout_program dim (by unfold fairWidth; omega) (g.room _)
    (owner_final _ len _) (by rw [Fintype.card_fin,len]; omega)
    ne (by unfold precision; positivity) _ _ _ _

theorem allFlows (G : Network V E) (len : ps.length = G.autoBits+1)
    (h : G.normalized.Approximates ps K) (qual : K ≤ 2^56*(G.autoBits:ℝ)^7) :
    G.AllFlows ps := G.allFlowsAlong _ len h qual

end GraphAlgorithms.Congestion.Network
