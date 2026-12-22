import Algorithms.Graph.FairFlow.Theory.Oracle

/-! A game for satisfying all cut tests simultaneously. The first
outcome is an improving cut. The second outcome is a bounded flow
whose divergence error passes every normalized test. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms.Order
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {I : Type} [Fintype I] (G : Network V E) (C : I → Finset V)
open RAMLib.Weights

def balanceGame {Y : Type} (reply : (I × Bool → ℝ) → Y ⊕ (E → ℝ))
    (err : (E → ℝ) → V → ℝ) (T : ℕ) :=
  let bits := orderDepth (Fintype.card (I × Bool))
  let payoff := fun f => G.readout C (err f)
  (play reply payoff blend 0 (1/(4*T)) (rounds bits T)).map id Prod.snd

def AffineError (err : (E → ℝ) → V → ℝ) :=
  ∀ (n : ℕ) x y v, ((n:ℝ)+1) * err (blend n x y) v = n * err x v + err y v

omit [Fintype V] in
theorem balanceGame_spec {Y : Type} (reply : (I × Bool → ℝ) → Y ⊕ (E → ℝ))
    (err : (E → ℝ) → V → ℝ) (good : (E → ℝ) → Prop) (cert : Y → Prop)
    (resp : ∀ w, (∀ i, 0 < w i) →
      match reply w with
      | .inl y => cert y
      | .inr x => good x ∧ ∑ j, w j * G.readout C (err x) j ≤ 0)
    (ran : ∀ f, good f → G.InRange C (err f))
    (conv : ∀ n x y, (n ≠ 0 → good x) → good y → good (blend n x y))
    (lin : AffineError err) {T : ℕ} (ht : 0 < T) :
    match G.balanceGame C reply err T with
    | .inl y => cert y
    | .inr f => good f ∧ G.Small C (err f) (2*(1/T)) := by
  let bits := orderDepth (Fintype.card (I × Bool))
  let payoff := fun f => G.readout C (err f)
  have rule : Rules reply payoff blend good cert := by
    refine ⟨fun w hw => ?_,conv,fun n x y i => G.readout_affine C n _ _ _ (lin n x y) i⟩
    have h := resp w hw
    generalize reply w = ans at h ⊢
    cases ans with
    | inl y => exact h
    | inr f => exact ⟨h.1,(ran f h.1).unit,h.2⟩
  have run := rule.solve 0 (bits := bits) Nat.lt_log2_self.le (Nat.succ_pos _) ht
  change match (play reply payoff blend 0 (1/(4*T)) (rounds bits T)).map id Prod.snd with
    | .inl y => cert y
    | .inr f => good f ∧ G.Small C (err f) (2*(1/T))
  generalize play reply payoff blend 0 (1/(4*T)) (rounds bits T) = ans at run ⊢
  rcases ans with y|⟨w,f⟩
  · exact run
  exact ⟨run.1,(ran f run.1).small run.2⟩

variable {G C} {s t : V} {S : Finset V} {r b : ℝ} {hr : 0 ≤ r}

omit [Fintype V] in
theorem sent_blend (G : Network V E) (S : Finset V) (n : ℕ) (x y : E → ℝ) :
    ((n:ℝ)+1)*G.sent S (blend n x y) = n*G.sent S x + G.sent S y := by
  simp only [sent,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm ((n:ℝ)+1),blend_eq,mul_add,mul_left_comm (G.cross S i)]

omit [Fintype V] in
theorem imbalance_affine (G : Network V E) (s t : V) (S : Finset V) :
    AffineError (G.imbalance s t S) := by
  intro n x y v
  simp only [imbalance,Pi.sub_apply,mul_sub,net_blend,pair,mul_ite,mul_zero,sent_blend]
  split_ifs <;> ring

omit [Fintype V] in
theorem Within.blend {n : ℕ} {x y : E → ℝ}
    (hx : n ≠ 0 → G.Within S r b hr x) (hy : G.Within S r b hr y) :
    G.Within S r b hr (Network.blend n x y) := by
  refine ⟨Bounded.blend (fun h => (hx h).1) hy.1,?_⟩
  have a : n * (r*G.cut S-G.sent S x) ≤ n*b := by
    by_cases hn : n = 0
    · simp [hn]
    exact mul_le_mul_of_nonneg_left (hx hn).2 (Nat.cast_nonneg _)
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (n:ℝ)+1)).mp
  linarith [G.sent_blend S n x y,hy.2]

def probe (G : Network V E) (C : I → Finset V) (s t : V) (S : Finset V)
    (r b : ℝ) (hr : 0 ≤ r) (T : ℕ) :=
  G.balanceGame C (G.exchange C s t S r b hr) (G.imbalance s t S) T

theorem probe_spec (h : G.Monitored C s t S) (le : r ≤ 1) (hr : 0 ≤ r)
    (hb : 0 < b) {T : ℕ} (ht : 0 < T) :
    match G.probe C s t S r b hr T with
    | .inl Z => G.Improved s t S r b hr Z
    | .inr f => G.Within S r b hr f ∧ G.Small C (G.imbalance s t S f) (2*(1/T)) := by
  have ans := G.balanceGame_spec C (G.exchange C s t S r b hr) (G.imbalance s t S) (G.Within S r b hr) (G.Improved s t S r b hr)
      (fun w _ => by
        have z := exchange_spec h hr hb w
        generalize G.exchange C s t S r b hr w = a at z ⊢
        cases a <;> exact z) (fun _ ok => h.inRange (ok.bounded le))
      (fun _ _ _ => Within.blend) (G.imbalance_affine _ _ _) ht
  unfold probe
  generalize G.balanceGame C (G.exchange C s t S r b hr) (G.imbalance s t S) T = a at ans ⊢
  cases a <;> exact ans

end GraphAlgorithms.Congestion.Network
