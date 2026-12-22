import Algorithms.Graph.Congestion.Theory.Stars

/-! LRW §5.1. The indices none, some true and some false represent x, s
and t respectively. Each restricted partition still has exactly one
membership per vertex of A, even when some intersections disappear. -/

noncomputable section
namespace GraphAlgorithms.Congestion
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V]

def memberships (A : Finset V) (ps : List (V → V)) :=
  (ps.map fun P => ∑ x, (block P x ∩ A).card).sum

theorem memberships_eq (A : Finset V) (ps : List (V → V)) :
    memberships A ps = ps.length * A.card := by
  have h (P : V → V) : ∑ x, (block P x ∩ A).card = A.card := by
    have eq (x : V) : block P x ∩ A = A.filter fun v => P v = x := by
      ext; simp [and_comm]
    simp_rw [eq]
    simpa using sum_fiberwise A P (fun _ => (1:ℕ))
  unfold memberships
  simp_rw [h]
  simp

namespace Network
variable [Fintype E] (G : Network V E) (A : Finset V) (P : V → V)
  (γ : ℝ) (s t : V → ℝ)

/-- Spoke capacities of Definition 5.3. -/
def spokes : Option Bool → V → ℝ
  | none => fun v => γ * G.rootWeight P A v
  | some true => s
  | some false => t

/-- Assumption (⋆) of Lemma 5.5. The parameter B concerns the added
capacities and may differ from the transfer parameter β. -/
def Compatible (ps : List (V → V)) (B : ℝ) : Prop :=
  ∀ R ∈ ps, ∀ x, let S := block R x ∩ A
    (∑ v ∈ S, s v) + (∑ v ∈ S, t v) + γ * G.cut S ≤ B * G.cut (block R x)

variable {G A γ s t} {ps : List (V → V)} {α β B : ℝ}

theorem spoke_cost (hg : 0 < γ) (ok : G.Compatible A γ s t (levels id ps) B)
    (R) (h : R ∈ levels id ps) (x : V) :
    (∑ i, ∑ v ∈ block R x ∩ A, G.spokes A (last id ps) γ s t i v) ≤
      (B+γ) * G.cut (block R x) := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp only [spokes,← mul_sum]
  have r := mul_le_mul_of_nonneg_left (G.root_sum h x A) hg.le
  have c := ok R h x
  dsimp only at c
  linarith

/-- Lemma 5.5 with the explicit congestion factor from its proof and the
membership count needed by the fair cut/flow subroutine. -/
theorem augmented (ha : 1 ≤ α) (hb : 1 ≤ β)
    (chain : (id :: ps).IsChain (G.Step α β))
    (hg : 0 < γ) (small : γ ≤ 1) (pos : 1 ≤ B)
    (hs : ∀ v ∈ A, 0 ≤ s v) (ht : ∀ v ∈ A, 0 ≤ t v)
    (ok : G.Compatible A γ s t (levels id ps) B) :
    let c := G.spokes A (last id ps) γ s t
    memberships A (levels id ps) + 3 = (ps.length+1) * A.card + 3 ∧
    ∀ (d : V → ℝ) (D : Option Bool → ℝ), (∑ v ∈ A, d v) + ∑ i, D i = 0 →
      G.StarTests A c (levels id ps) d D →
      G.StarRoutes A c d D (1+(1+2*(B+γ))*(quality (ps.length+1) α β+1)/γ) := by
  refine ⟨by rw [memberships_eq,levels_length], fun d D bal test => ?_⟩
  apply star_approximator ha hb chain hg small (by linarith : 0 ≤ B+γ)
    _ none (fun _ _ => le_rfl) (spoke_cost hg ok) bal test
  rintro (_|(_|_))
  · exact fun v _ => mul_nonneg hg.le (G.degree_nonneg _ v)
  · exact ht
  exact hs

end Network
end GraphAlgorithms.Congestion
