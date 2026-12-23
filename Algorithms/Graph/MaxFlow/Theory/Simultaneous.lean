import Algorithms.Graph.MaxFlow.Theory.Accelerated
import Algorithms.Graph.MaxFlow.Theory.Precision
import Algorithms.Graph.FairFlow.Theory.Restore

/-! One sampled hierarchy serves every pair and tolerance for the accelerated
solver. Normalization and restoration account for arbitrary nonnegative real
capacities, including graphs with no positive edges. This theorem concerns
the mathematical algorithm on a finite random tape. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex
open SC Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Network V E)

def width (b : ℕ) := 2^58 * b^7

def solve (ps : List (V → V)) (s t : V) (ε : ℝ) :=
  let z := accelerated G.normalized (testsAt ps) s t ε (width G.autoBits)
    G.autoBits (Setup.inverse ε)
  (z.side,z.threshold / (1+ε/2) * G.unitCap,G.restore z.current)

local notation "B" => G.autoBits
local notation "K" => qualityBound B (confidence B B)

theorem solve_spec {ps : List (V → V)} {s t : V} {ε : ℝ}
    (good : G.Approximates ps K) (ne : s ≠ t) (pos : 0 < ε) (hi : ε ≤ 1) :
    let (S,q,f) := solve G ps s t ε
    Separates s t S ∧ G.ApproxMax s t ε q f ∧ G.cut S ≤ (1+ε)*q := by
  obtain ⟨lo,bound⟩ := quality_bound G.normalized_input.pos
  have wide : 4*K ≤ (width B : ℝ) := by
    unfold width
    push_cast
    linarith only [bound]
  have ctrl := ((G.normalized_approximates_iff (zero_le_one.trans lo)).mpr good).controls
  obtain ⟨sep,ans,cut⟩ := accelerated_spec ne ctrl lo G.normalized_input.ratio wide
    pos hi (Setup.inverse_ge ε)
  exact ⟨sep,ApproxMax.restore sep ans cut⟩

/-- The simultaneous event includes a certificate for the original
capacities and the number of signed tests. The solver itself requires
neither the distortion nor the inverse tolerance as an extra input. -/
theorem simultaneous :
    risk (fun a : Tape V B (confidence B B) =>
      let ps := G.normalized.partitions B a
      G.normalized.computedCalls B a ∧ G.Approximates ps K ∧
      Fintype.card ((Fin ps.length × V) × Bool) = 2*((B+1)*Fintype.card V) ∧
      ∀ (s t : V) (ε : ℝ), s ≠ t → 0 < ε → ε ≤ 1 →
        let (S,q,f) := solve G ps s t ε
        Separates s t S ∧ G.ApproxMax s t ε q f ∧ G.cut S ≤ (1+ε)*q) ≤ 1/2^B := by
  apply le_trans _ G.normalized_input.computed
  apply risk_mono
  rintro a ⟨calls,size,good,_⟩
  have cert := G.normalized_approximates
    (zero_le_one.trans (quality_bound G.normalized_input.pos).1) good
  refine ⟨calls,cert,?_,fun _ _ _ ne pos hi => solve_spec G cert ne pos hi⟩
  rw [memberships_eq,card_univ] at size
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,size,mul_comm]

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex
