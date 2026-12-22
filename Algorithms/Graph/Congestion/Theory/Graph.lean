import Algorithms.Graph.Congestion.Theory.Parameters
import Algorithms.Graph.Cut.Theory

/-! Use the randomized hierarchy directly on the graph library's
indexed edge arrays. The contracts use the existing incidence operator
and cut capacity, with precisely the same convention for loops. -/
noncomputable section
namespace GraphAlgorithms.Graph
open Matrix MatrixAlgorithms Congestion Congestion.Network
variable {n m : ℕ} (G : Graph n m)

def network : Network (Fin n) (Fin m) := ⟨G.src,G.dst,G.weight,G.nonneg⟩

theorem network_net (f : Vec m) : G.network.net f = G.incidenceᵀ *ᵥ f := by
  ext v
  simp [Network.net,Network.column,network,incidence,mulVec,dotProduct,eq_comm]

theorem network_cut (S : Finset (Fin n)) : G.network.cut S = Cut.capacity G S := by
  apply Finset.sum_congr rfl
  intro e _
  by_cases a : G.src e ∈ S <;> by_cases b : G.dst e ∈ S <;>
    simp [network,Network.cross,a,b]

def FeasibleAt (d : Vec n) (r : ℝ) :=
  ∃ f : Vec m, G.incidenceᵀ *ᵥ f = d ∧ ∀ e, |f e| ≤ r * G.weight e

def PassesAt (ps : List (Fin n → Fin n)) (d : Vec n) (r : ℝ) :=
  ∀ P ∈ ps, ∀ x, |∑ v ∈ block P x, d v| ≤ r * Cut.capacity G (block P x)

theorem feasible_iff (d : Vec n) (r : ℝ) : G.FeasibleAt d r ↔ G.network.Routes d r := by
  simp only [FeasibleAt,Network.Routes,network_net]
  rfl

theorem passes_iff (ps : List (Fin n → Fin n)) (d : Vec n) (r : ℝ) :
    G.PassesAt ps d r ↔ G.network.Below ps d r := by
  simp only [PassesAt,Network.Below,network_cut]

theorem congestion_approximator [FairRoutine (Fin n) (Fin m)] {W : ℕ}
    (unit : ∀ e, 1 ≤ G.weight e) (cap : ∀ e, G.weight e ≤ W) :
    let b := multiBits n m W
    let c := confidence b b
    SC.risk (fun t : Tape (Fin n) b c =>
      let ps := levels id (G.network.generate b c t).1
      ps.length = b+1 ∧ ∀ d r, 0 ≤ r →
        (G.FeasibleAt d r → G.PassesAt ps d r) ∧
        (G.PassesAt ps d r → G.FeasibleAt d (r*(2^56*b^7)))) ≤ 1/2^b := by
  have g : G.network.Input (multiBits n m W) := by
    simpa only [Fintype.card_fin] using input_general (G := G.network) unit cap
  apply le_trans _ g.approximator
  apply SC.risk_mono
  intro t ok
  have h := ok.2.2.1
  refine ⟨?_,fun d r hr => ⟨?_,?_⟩⟩
  · rw [levels_length,generate_length]
  · exact fun u => (G.passes_iff _ _ _).mpr (h.lower d r ((G.feasible_iff _ _).mp u))
  intro u
  obtain ⟨f,eq,bd⟩ := h.upper d r hr ((G.passes_iff _ _ _).mp u)
  exact (G.feasible_iff _ _).mpr ⟨f,eq,bd.mono (mul_le_mul_of_nonneg_left ok.2.2.2.1 hr)⟩

end GraphAlgorithms.Graph
