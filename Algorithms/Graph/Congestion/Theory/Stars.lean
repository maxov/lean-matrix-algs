import Algorithms.Graph.Congestion.Theory.Contract

/-! Multiple stars attached to an induced graph. The vertices on A and
the star centres are indexed separately. A positive spoke flow goes
from the centre to its leaf. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E I : Type} [DecidableEq V] [Fintype E] [Fintype I]

omit [DecidableEq V] in
/-- The singleton cut at a centre suffices to allocate its demand.
The formula also covers an isolated centre. -/
theorem allocate (A : Finset V) (c : V → ℝ) (nn : ∀ v ∈ A, 0 ≤ c v)
    (D : ℝ) (test : |D| ≤ ∑ v ∈ A, c v) :
    ∃ g : V → ℝ, (∑ v ∈ A, g v) = D ∧ ∀ v ∈ A, |g v| ≤ c v := by
  let m := ∑ v ∈ A, c v
  have hn : 0 ≤ m := (abs_nonneg D).trans test
  by_cases z : m = 0
  · have dz := abs_nonpos_iff.mp (test.trans z.le)
    exact ⟨fun _ => 0,by simp [dz],fun v hv => by simpa using nn v hv⟩
  have pos := lt_of_le_of_ne hn (Ne.symm z)
  refine ⟨fun v => D / m * c v, ?_, fun v hv => ?_⟩
  · rw [← mul_sum]
    exact div_mul_cancel₀ _ z
  rw [abs_mul,abs_div,abs_of_pos pos,abs_of_nonneg (nn v hv)]
  exact mul_le_of_le_one_left (nn v hv) ((div_le_one pos).mpr test)

variable (G : Network V E)

def StarRoutes (A : Finset V) (c : I → V → ℝ) (d : V → ℝ) (D : I → ℝ) (k : ℝ) : Prop :=
  ∃ (f : E → ℝ) (g : I → V → ℝ), (G.induced A).Bounded f k ∧
    (∀ i v, v ∈ A → |g i v| ≤ k * c i v) ∧
    (∀ i, ∑ v ∈ A, g i v = D i) ∧
    ∀ v ∈ A, (G.induced A).net f v - ∑ i, g i v = d v

def StarTests [Fintype V] (A : Finset V) (c : I → V → ℝ) (ps : List (V → V))
    (d : V → ℝ) (D : I → ℝ) : Prop :=
  (∀ i, |D i| ≤ ∑ v ∈ A, c i v) ∧
  ∀ R ∈ ps, ∀ x, let S := block R x ∩ A
    |∑ v ∈ S, d v| ≤ (G.induced A).cut S + ∑ i, ∑ v ∈ S, c i v

variable {G} {A : Finset V} {c : I → V → ℝ} {d : V → ℝ} {D : I → ℝ}
  [Fintype V] {ps : List (V → V)} {α β γ B : ℝ}

/-- Claim 5.6 generalized to any finite collection of stars. -/
theorem after_spokes (test : G.StarTests A c (levels id ps) d D)
    (cost : ∀ R ∈ levels id ps, ∀ x,
      (∑ i, ∑ v ∈ block R x ∩ A, c i v) ≤ B * G.cut (block R x))
    {g : I → V → ℝ} (cap : ∀ i v, v ∈ A → |g i v| ≤ c i v)
    (R) (hr : R ∈ levels id ps) (x : V) :
    |∑ v ∈ block R x ∩ A, (d v + ∑ i, g i v)| ≤ (1+2*B) * G.cut (block R x) := by
  let S := block R x ∩ A
  have bound : |∑ i, ∑ v ∈ S, g i v| ≤ ∑ i, ∑ v ∈ S, c i v := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v h => cap i v (mem_inter.mp h).2)
  rw [sum_add_distrib,sum_comm (s := S)]
  refine (abs_add_le _ _).trans ((add_le_add (test.2 R hr x) bound).trans ?_)
  unfold S
  linarith [cost R hr x, G.induced_cut A (block R x)]

/-- Route the star demands, then use the designated root star for the
remaining demand. The root may have zero weight on some vertices. -/
theorem star_approximator [DecidableEq I] (ha : 1 ≤ α) (hb : 1 ≤ β)
    (chain : (id :: ps).IsChain (G.Step α β))
    (hg : 0 < γ) (small : γ ≤ 1) (pos : 0 ≤ B)
    (nn : ∀ i v, v ∈ A → 0 ≤ c i v)
    (root : I) (cover : ∀ v ∈ A, γ * G.rootWeight (last id ps) A v ≤ c root v)
    (cost : ∀ R ∈ levels id ps, ∀ x,
      (∑ i, ∑ v ∈ block R x ∩ A, c i v) ≤ B * G.cut (block R x))
    (bal : (∑ v ∈ A, d v) + ∑ i, D i = 0)
    (test : G.StarTests A c (levels id ps) d D) :
    G.StarRoutes A c d D (1+(1+2*B)*(quality (ps.length+1) α β+1)/γ) := by
  classical
  choose g total cap using fun i => allocate A (c i) (nn i) (D i) (test.1 i)
  let b := fun v => d v + ∑ i, g i v
  have hz : ∑ v ∈ A, b v = 0 := by
    unfold b
    rw [sum_add_distrib,sum_comm (s := A)]
    simp_rw [total]
    exact bal
  let M := 1+2*B
  let K := quality (ps.length+1) α β
  have kp : 0 ≤ K := by
    have : 0 < α := by linarith
    have : 0 < β := by linarith
    unfold K quality
    positivity
  have mp : 0 < M := by unfold M; positivity
  let L := M*(K+1)/γ
  have lp : 0 ≤ L := by unfold L; positivity
  obtain ⟨f,z,hf,net,zero,bound⟩ := contract ha hb chain (d := b) A mp hz
    (after_spokes test cost cap)
  let j := fun i v => g i v + if root = i then z v else 0
  refine ⟨f,j,hf.mono ?_,?_,?_,?_⟩
  · change M*K ≤ 1 + L
    have h : M*(K+1) ≤ L := (le_div_iff₀ hg).mpr
      (mul_le_of_le_one_right (by positivity) small)
    linarith
  · intro i v hv
    change |j i v| ≤ (1+L)*c i v
    unfold j
    rw [add_mul,one_mul]
    refine (abs_add_le _ _).trans (add_le_add (cap i v hv) ?_)
    split
    next e =>
      subst i
      apply (bound v hv).trans
      have eq : L * γ = M * (K+1) := div_mul_cancel₀ _ hg.ne'
      exact le_trans (le_of_eq (congrArg (fun x => x * G.rootWeight (last id ps) A v) eq.symm))
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (cover v hv) lp)
    rw [abs_zero]
    exact mul_nonneg lp (nn i v hv)
  · intro i
    simp [j,sum_add_distrib,sum_ite_irrel,total,zero]
  intro v hv
  have eq := net v hv
  unfold b at eq
  simp only [j,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
  linarith

end GraphAlgorithms.Congestion.Network
