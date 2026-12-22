import Algorithms.Graph.FairFlow.Theory.Correct
import Algorithms.Graph.FairFlow.Theory.Tree

/-! A flow game for a demand known to be feasible. The average flow
is feasible and the residual has small congestion in the same graph.
The solver receives only the demand and the family of tests. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms.Order
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {I : Type} [Fintype I] (G : Network V E) (C : I → Finset V)

omit [DecidableEq V] [Fintype E] [Fintype V] in
theorem downhill_bound (p : V → ℝ) : G.Bounded (G.downhill p) 1 := by
  intro i
  unfold downhill
  split <;> simp [abs_of_nonneg (G.nonneg _)]

theorem downhill_max (p : V → ℝ) {d : V → ℝ} (h : G.Routes d 1) :
    ∑ v, p v * (d - G.net (G.downhill p)) v ≤ 0 := by
  obtain ⟨f,rfl,bd⟩ := h
  simp only [Pi.sub_apply,mul_sub,sum_sub_distrib,net_price,downhill_price,sub_nonpos]
  apply sum_le_sum
  intro i _
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa using bd i) (abs_nonneg _)

omit [Fintype V] in
theorem residual_affine (d : V → ℝ) : AffineError (fun f => d - G.net f) := by
  intro n x y v
  simp only [Pi.sub_apply,mul_sub,net_blend]
  ring

def onePass (T : ℕ) (d : V → ℝ) :=
  let reply := fun w => Sum.inr (α := Empty) (G.downhill (G.prices C w))
  (G.balanceGame C reply (fun f => d-G.net f) T).elim Empty.elim id

variable {G C} {K : ℝ} {d : V → ℝ} {T : ℕ}

omit [Fintype V] [Fintype I] in
theorem Routes.range (h : G.Routes d 1) {f : E → ℝ} (bd : G.Bounded f 1) :
    G.InRange C (d-G.net f) := by
  obtain ⟨j,rfl,b⟩ := h
  intro i
  simp only [Pi.sub_apply,sum_sub_distrib]
  exact (abs_sub _ _).trans ((add_le_add (b.cut_le _) (bd.cut_le _)).trans
    (le_of_eq (by ring)))

theorem onePass_spec (C : I → Finset V) (h : G.Routes d 1) (ht : 0 < T) :
    let f := G.onePass C T d
    G.Bounded f 1 ∧ G.Small C (d-G.net f) (2*(1/T)) := by
  let reply := fun w => Sum.inr (α := Empty) (G.downhill (G.prices C w))
  let err := fun f => d-G.net f
  have m := G.balanceGame_spec C reply err (fun f => G.Bounded f 1) (fun _ => False)
    (fun w _ => ⟨G.downhill_bound _,by
      rw [prices_eq]
      exact G.downhill_max _ h⟩)
    (fun _ b => h.range b) (fun _ _ _ => Bounded.blend) (G.residual_affine d) ht
  change let f := (G.balanceGame C reply err T).elim Empty.elim id
         G.Bounded f 1 ∧ G.Small C (err f) (2*(1/T))
  generalize G.balanceGame C reply err T = a at m ⊢
  rcases a with y|f
  · exact y.elim
  exact m

omit [Fintype V] in
theorem Routes.scale {x y : ℝ} (h : G.Routes d x) (hy : 0 ≤ y) :
    G.Routes (fun v => y*d v) (y*x) := by
  obtain ⟨f,eq,bd⟩ := h
  refine ⟨fun i => y*f i,by rw [net_smul,eq],fun i => ?_⟩
  rw [abs_mul,abs_of_nonneg hy,mul_assoc]
  exact mul_le_mul_of_nonneg_left (bd i) hy

omit [Fintype V] in
theorem Routes.relax {x y : ℝ} (h : G.Routes d x) (le : x ≤ y) : G.Routes d y := by
  obtain ⟨f,eq,bd⟩ := h
  exact ⟨f,eq,bd.mono le⟩

theorem Routes.balanced {x : ℝ} (h : G.Routes d x) : ∑ v, d v = 0 := by
  obtain ⟨f,rfl,_⟩ := h
  exact G.net_total f

theorem Controls.reduce (h : G.Controls C K) (ht : 0 < T) (wide : 4*K ≤ T)
    (feas : G.Routes d 1) :
    let f := G.onePass C T d
    G.Bounded f 1 ∧ G.Routes (fun v => 2*(d-G.net f) v) 1 := by
  let f := G.onePass C T d
  obtain ⟨bd,small⟩ := onePass_spec C feas ht
  have bal : ∑ v, (d-G.net f) v = 0 := by simp [sum_sub_distrib,feas.balanced]
  have next := h.route bal small (by positivity)
  refine ⟨bd,(next.scale (by norm_num : (0:ℝ) ≤ 2)).relax ?_⟩
  field_simp
  linarith

end GraphAlgorithms.Congestion.Network
