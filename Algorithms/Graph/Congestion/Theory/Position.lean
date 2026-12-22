import Algorithms.Graph.Congestion.Theory.Response

/-! States and deterministic invariants for Appendix A. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {G : Network V E} {P : V → V} {A W U : Finset V} {φ T : ℝ} {i : ℕ}

structure Game (G : Network V E) (P : V → V) (A : Finset V) (φ T : ℝ) : Prop where
  pos : 0 < G.weight P A
  hp : 0 < φ
  time : 2 ≤ T

def tolerance (T : ℝ) := 1/(18*T^2)

omit [Fintype V] in
theorem Game.params (g : G.Game P A φ T) :
    0 < tolerance T ∧ tolerance T ≤ 1/18 ∧ 3*tolerance T*T = 1/(6*T) := by
  have := g.time
  have ht : 0 < T := by linarith
  unfold tolerance
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by nlinarith),by field_simp; ring⟩

structure Position (V : Type) where
  active : Finset V
  rows : V → V → ℝ

def Position.start (A : Finset V) : Position V := ⟨A,initial⟩

structure Legal (G : Network V E) (P : V → V) (A : Finset V)
    (φ T : ℝ) (i : ℕ) (s : Position V) : Prop where
  subset : s.active ⊆ A
  size : 3*(G.weight P A - ∑ v ∈ s.active, G.rootWeight P A v) ≤ 2*G.weight P A
  cost : (G.induced A).cut (A \ s.active) ≤ φ*(G.weight P A -
    (∑ v ∈ s.active, G.rootWeight P A v) + 3*tolerance T*i*G.weight P A)
  transport : (G.induced A).Transports (masked s.active (G.rootWeight P A)) s.rows (i*(1/(12*φ)))

def stopped (G : Network V E) (P : V → V) (A : Finset V) (W : Finset V) : Prop :=
  G.weight P A / (6*2) ≤ G.weight P A - ∑ v ∈ W, G.rootWeight P A v

open Classical in
def gamePotential (G : Network V E) (P : V → V) (A : Finset V) (s : Position V) :=
  let w := masked s.active (G.rootWeight P A)
  if G.stopped P A s.active then 0 else scatter w w s.rows s.rows

def Play (G : Network V E) (P : V → V) (A : Finset V) (φ T : ℝ)
    (s : Position V) (ε : V → Bool) (t : Position V) : Prop :=
  (G.stopped P A s.active ∧ t = s) ∨
  (¬G.stopped P A s.active ∧ ∃ K,
    G.Response P A s.active t.active φ (tolerance T) (projection s.rows ε) K ∧
    t.rows = diffuse (masked t.active (G.rootWeight P A)) K s.rows)

variable {s t : Position V} {ε : V → Bool}

theorem Game.start (_g : G.Game P A φ T) :
    G.Legal P A φ T 0 (.start A) := by
  constructor
  · exact Subset.refl _
  · simp [Position.start,weight]
    exact G.weight_nonneg P A
  · simp [Position.start,weight,cut,cross]
  simpa [Position.start] using (G.induced A).initial_transport (masked A (G.rootWeight P A))

omit [Fintype V] in
theorem Game.mass (_g : G.Game P A φ T) (h : ¬G.stopped P A W) :
    11*G.weight P A < 12*∑ v ∈ W, G.rootWeight P A v := by
  unfold stopped at h
  linarith

omit [Fintype V] in
theorem masked_root (G : Network V E) (P : V → V) (A W : Finset V) (v : V) :
    0 ≤ masked W (G.rootWeight P A) v := by
  unfold masked
  split; exacts [G.degree_nonneg _ _,le_rfl]

theorem Play.legal (h : G.Play P A φ T s ε t) (g : G.Game P A φ T)
    (old : G.Legal P A φ T i s) : G.Legal P A φ T (i+1) t := by
  have hp := g.hp
  rcases h with ⟨_,rfl⟩|⟨live,K,r,eq⟩
  · refine ⟨old.subset,old.size,old.cost.trans ?_,?_⟩
    · push_cast
      apply mul_le_mul_of_nonneg_left _ hp.le
      linarith [mul_nonneg g.params.1.le g.pos.le]
    intro S
    apply (old.transport S).trans
    push_cast
    linarith [mul_nonneg (by positivity : 0 ≤ 1/(12*φ)) ((G.induced A).cut_nonneg S)]
  refine ⟨r.subset.trans old.subset,?_,?_,?_⟩
  · linarith [r.size,g.mass live]
  · push_cast
    linarith [r.cost,old.cost]
  rw [eq,Nat.cast_succ,add_mul,one_mul]
  exact r.joint.transport (masked_mono (G.degree_nonneg _) r.subset) old.transport r.costK

end GraphAlgorithms.Congestion.Network
