import Algorithms.Graph.Congestion.Theory.Incidences

/-! LRW Theorem 5.10. The fair oracle of Theorem 5.9 needs a
congestion bound and a size bound. Vertices outside U are isolated
in the padded representation and carry zero demand. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  (G : Network V E) (U : Finset V) (c : Option Bool → V → ℝ)
  (nn : ∀ i v, v ∈ U → 0 ≤ c i v)

structure Ready (ps : List (V → V)) (K : ℝ) (N : ℕ) : Prop where
  size : memberships U (levels id ps) + 3 + (live (G.attach U c nn).cap).card ≤ N
  routes : ∀ (d : V → ℝ) (D : Option Bool → ℝ), (∑ v ∈ U, d v) + ∑ i, D i = 0 →
    G.StarTests U c (levels id ps) d D →
    (G.attach U c nn).Routes (Sum.elim (masked U d) D) K

variable {G U c} {ps : List (V → V)} {b k : ℕ} {A : Finset V}
  {α β γ B : ℝ}

theorem ready (ha : 1 ≤ α) (hb : 1 ≤ β)
    (chain : (id :: ps).IsChain (G.Step α β))
    (hg : 0 < γ) (small : γ ≤ 1) (pos : 0 ≤ B)
    (cover : ∀ v ∈ U, γ * G.rootWeight (last id ps) U v ≤ c none v)
    (cost : ∀ Q ∈ levels id ps, ∀ x, (∑ i, ∑ v ∈ block Q x ∩ U, c i v) ≤
      B * G.cut (block Q x)) :
    G.Ready U c nn ps (1+(1+2*B)*(quality (ps.length+1) α β+1)/γ)
      ((ps.length+4)*G.regionSize U+3) := by
  constructor
  · rw [memberships_eq,levels_length]
    have h : U.card ≤ G.regionSize U := (Nat.le_add_right _ _).trans (G.induced_size U)
    have := Nat.mul_le_mul_left ps.length h
    have := G.attach_size U c nn
    simp only [Nat.add_mul,one_mul]
    omega
  intro d D bal test
  exact (star_approximator ha hb chain hg small pos nn none cover cost bal test).attach_routes nn

theorem Ready.mono {K K' : ℝ} {N N' : ℕ} {nn : ∀ i v, v ∈ U → 0 ≤ c i v}
    (h : G.Ready U c nn ps K N) (le : K ≤ K') (len : N ≤ N') :
    G.Ready U c nn ps K' N' := by
  refine ⟨h.size.trans len,fun d D bal tests => ?_⟩
  obtain ⟨f,eq,hf⟩ := h.routes d D bal tests
  exact ⟨f,eq,hf.mono le⟩

def inverseRoot (b k : ℕ) := 36 * (gameRounds b k)^2 * (192*depth b)
def oracleQuality (b k : ℕ) := 1+201*(qualityBound b k+1)*(inverseRoot b k : ℝ)

omit [DecidableEq V] [Fintype V] in
theorem prefix_quality (bp : 0 < b) (len : ps.length ≤ b) (k : ℕ) :
    quality (ps.length+1) (alpha b k) (beta b) ≤ qualityBound b k := by
  obtain ⟨_,_,_,ha,hb⟩ := parameters bp k
  have : 0 ≤ alpha b k := by linarith
  have : 0 ≤ beta b := by linarith
  unfold qualityBound quality
  gcongr

theorem uniform_ready (g : G.Input b) (len : ps.length ≤ b)
    (chain : (id :: ps).IsChain (G.Step (alpha b k) (beta b))) (sub : U ⊆ A)
    (hg : 0 < γ) (small : γ ≤ 1) (price : 1/γ ≤ inverseRoot b k)
    (cover : ∀ v ∈ U, γ * G.rootWeight (last id ps) U v ≤ c none v)
    (cost : ∀ Q ∈ levels id ps, ∀ x, (∑ i, ∑ v ∈ block Q x ∩ U, c i v) ≤
      100 * G.cut (block Q x)) :
    G.Ready U c nn ps (oracleQuality b k) ((b+4)*G.regionSize A+3) := by
  obtain ⟨_,_,_,ha,hb⟩ := parameters g.pos k
  apply (ready nn ha hb chain hg small (by norm_num) cover cost).mono
  · have a : 0 ≤ alpha b k := by linarith
    have d : 0 ≤ beta b := by linarith
    have pos : 0 ≤ quality (ps.length+1) (alpha b k) (beta b) := by unfold quality; positivity
    rw [oracleQuality,← mul_one_div,show (1:ℝ)+2*100 = 201 by norm_num]
    have : 0 ≤ qualityBound b k := pos.trans (prefix_quality g.pos len k)
    gcongr
    exact prefix_quality g.pos len k
  have := G.region_mono sub
  gcongr

end GraphAlgorithms.Congestion.Network
