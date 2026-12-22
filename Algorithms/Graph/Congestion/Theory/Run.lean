import Algorithms.Foundations.Probability.Decay
import Algorithms.Graph.Congestion.Theory.Position

/-! Iterating the matching game on a uniform tape. A strategy is
fixed in advance and sees the current state and one fresh sign vector. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset SC
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {G : Network V E} {P : V → V} {A : Finset V} {φ T : ℝ} {i b : ℕ}

theorem game_nn (G : Network V E) (P : V → V) (A : Finset V) (s : Position V) :
    0 ≤ G.gamePotential P A s := by
  unfold gamePotential
  dsimp only
  split
  · exact le_rfl
  exact scatter_nn (G.masked_root _ _ _) (G.masked_root _ _ _) _ _

def Strategy (G : Network V E) (P : V → V) (A : Finset V) (φ T : ℝ)
    (step : Position V → (V → Bool) → Position V) : Prop :=
  ∀ i s, G.Legal P A φ T i s → ∀ ε, G.Play P A φ T s ε (step s ε)

section
open Classical
variable (G P A φ T) [FairRoutine V E] (ps : List (V → V))

/-- A deterministic choice for each possible observation. -/
def reply (W : Finset V) (p : V → ℝ) : (Finset V × (V → V → ℝ)) × ℕ :=
  if h : G.Game P A φ T ∧ W ⊆ A ∧ 0 < ∑ v ∈ W, G.rootWeight P A v then
    (answer ps h.1.params.1.le h.1.params.2.1 h.1.hp h.2.1 h.2.2 p).val
  else ((W,0),0)

theorem reply_congr {W : Finset V} {p q : V → ℝ} (eq : ∀ v ∈ W, p v = q v) :
    G.reply P A φ T ps W p = G.reply P A φ T ps W q := by
  have m : masked W p = masked W q := by
    funext v
    by_cases h : v ∈ W
    · simp [masked,h,eq v h]
    simp [masked,h]
  unfold reply
  split
  · simp only [answer,m]
  rfl

def transition (s : Position V) (ε : V → Bool) : Position V :=
  if G.stopped P A s.active then s else
    let a := (G.reply P A φ T ps s.active (projection s.rows ε)).1
    ⟨a.1,diffuse (masked a.1 (G.rootWeight P A)) a.2 s.rows⟩

variable {G P A φ T}

theorem Game.transition (g : G.Game P A φ T) :
    G.Strategy P A φ T (G.transition P A φ T ps) := by
  intro i s legal ε
  by_cases h : G.stopped P A s.active
  · exact .inl ⟨h,by simp [Network.transition,h]⟩
  have pos : 0 < ∑ v ∈ s.active, G.rootWeight P A v := by linarith [g.mass h,g.pos]
  have ok : G.Game P A φ T ∧ s.active ⊆ A ∧
      0 < ∑ v ∈ s.active, G.rootWeight P A v := ⟨g,legal.subset,pos⟩
  rw [Network.transition,ite_eq_right h]
  simp only [reply,dite_eq_left ok]
  let op := answer ps g.params.1.le g.params.2.1 g.hp legal.subset pos (projection s.rows ε)
  exact .inr ⟨h,_,op.property.1,rfl⟩

omit [FairRoutine V E] in
theorem Game.strategy (g : G.Game P A φ T) : ∃ step, G.Strategy P A φ T step :=
  ⟨_,g.transition []⟩

end

variable {step : Position V → (V → Bool) → Position V}

theorem Strategy.stable (h : G.Strategy P A φ T step) (g : G.Game P A φ T) :
    ∀ i s, G.Legal P A φ T i s → ∀ ε, G.Legal P A φ T (i+1) (step s ε) :=
  fun i s old ε => (h i s old ε).legal g old

theorem Strategy.contract (h : G.Strategy P A φ T step) (g : G.Game P A φ T)
    (size : 4*(Fintype.card V : ℝ)^3 ≤ 2^b) (pos : 0 < b)
    (i : ℕ) (s : Position V) (old : G.Legal P A φ T i s) :
    av (fun ε => G.gamePotential P A (step s ε)) ≤
      (1-1/(6144*b)) * G.gamePotential P A s := by
  by_cases done : G.stopped P A s.active
  · have eq (ε) : step s ε = s :=
      ((h i s old ε).resolve_right (fun m => m.1 done)).2
    simp [eq,gamePotential,done]
  have w := G.masked_root P A s.active
  let X := s.rows
  rw [show G.gamePotential P A s =
    scatter (masked s.active (G.rootWeight P A)) (masked s.active (G.rootWeight P A)) X X by
      simp [gamePotential,done,X]]
  apply expected_contraction w size pos
  intro ε
  obtain ⟨_,K,r,eq⟩ := (h i s old ε).resolve_left (fun m => done m.1)
  by_cases z : G.stopped P A (step s ε).active
  · simpa only [gamePotential,z,↓reduceIte] using contracts_done w X b ε
  have half : (∑ u, masked s.active (G.rootWeight P A) u) ≤
      2 * ∑ u, masked (step s ε).active (G.rootWeight P A) u := by
    rw [masked_total,masked_total]
    have le : ∑ v ∈ s.active, G.rootWeight P A v ≤ G.weight P A :=
      sum_le_sum_of_subset_of_nonneg old.subset (fun v _ _ => G.degree_nonneg _ v)
    linarith [g.mass z,g.pos]
  obtain ⟨a,L,split,pay⟩ := r.progress
  simpa only [gamePotential,z,↓reduceIte,eq,X] using r.joint.contracts
    (masked_mono (G.degree_nonneg _) r.subset) half b ε split pay

theorem start_bound (G : Network V E) (P : V → V) (A : Finset V) :
    G.gamePotential P A (.start A) ≤ (Fintype.card V : ℝ) * (G.weight P A)^2 := by
  have nn := G.weight_nonneg P A
  let w := masked A (G.rootWeight P A)
  let n := (Fintype.card V : ℝ)
  have nw (u) : 0 ≤ w u := G.masked_root _ _ _ _
  have pt (u v : V) : energy (initial u - initial v) ≤ n := by
    apply le_trans (b := ∑ _ : V, (1:ℝ))
    · apply sum_le_sum
      intro i _
      by_cases x : u = i <;> by_cases y : v = i <;> simp [initial,x,y]
    simp [n]
  unfold gamePotential
  dsimp only [Position.start]
  split
  · positivity
  apply le_trans (b := ∑ u, w u * ∑ v, w v * n)
  · exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (pt u v) (nw v)) (nw u)
  have eq : ∑ u, w u = G.weight P A := masked_total _ _
  rw [← sum_mul,← sum_mul,eq]
  unfold n
  exact le_of_eq (by ring)

theorem Strategy.expected (h : G.Strategy P A φ T step) (g : G.Game P A φ T)
    (size : 4*(Fintype.card V : ℝ)^3 ≤ 2^b) (pos : 0 < b) (n : ℕ) :
    av (fun t => G.gamePotential P A (play step n (.start A) t)) ≤
      (1-1/(6144*b))^n * ((Fintype.card V : ℝ) * (G.weight P A)^2) := by
  have hb : (1:ℝ) ≤ b := by exact_mod_cast pos
  have rate : 0 ≤ 1-1/(6144*(b:ℝ)) :=
    sub_nonneg.mpr ((div_le_one (by positivity : (0:ℝ) < 6144*b)).mpr (by linarith))
  exact (av_play rate (h.stable g) (h.contract g size pos) g.start n).trans
    (mul_le_mul_of_nonneg_left (G.start_bound P A) (pow_nonneg rate _))

end GraphAlgorithms.Congestion.Network
