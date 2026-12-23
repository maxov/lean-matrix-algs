import Algorithms.Laplacian.Resistance.Theory.Projection

/-!
# Resistance estimates from approximate solves

A single family of k solves serves all requested pairs. The relative error
budget ε accommodates three effects together. They are approximating the
square roots of conductances, projection distortion and error in each solve.
-/
namespace GraphAlgorithms.Graph.Resistance
open Matrix MatrixAlgorithms Finset
noncomputable section
variable {n m k : ℕ} {G : Graph n m} {a : Vec m} {σ : Fin k → Fin m → Bool}
    {y : Fin k → Vec n} {α ε : ℝ}

/-- The answer uses the mean of squared drops, so no square root of the
number of rows needs to be computed. -/
def estimate (y : Fin k → Vec n) (u v : Fin n) : ℝ :=
  (∑ i, (y i u - y i v)^2) / k

private theorem perturbation {x z R d : ℝ} (hd : 0 < d) (err : (z-x)^2 ≤ d^2*R) :
    |z^2-x^2| ≤ d*x^2 + (1+d)*d*R := by
  have e := mul_le_mul_of_nonneg_left err (show 0 ≤ 1+d by positivity)
  apply (mul_le_mul_iff_right₀ hd).mp
  rw [← abs_of_pos hd, ← abs_mul, abs_of_pos hd]
  apply abs_le.mpr
  constructor
  · linarith only [e, sq_nonneg (d*x+(z-x)), mul_nonneg hd.le (sq_nonneg (z-x))]
  · linarith only [e, sq_nonneg (d*x-(z-x))]

private theorem mean_sq {f : Fin k → ℝ} :
    SC.av (fun i => (f i)^2) = (∑ i, (f i)^2) / k := by
  simp only [SC.av, RAMLib.Random.mean, Fintype.card_fin]

/-- Route the three error terms through one scalar inequality. R is the
resistance, Q the squared norm of its feature with approximate edge scales. -/
private theorem stable {x z : Fin k → ℝ} {R Q d : ℝ} (hk : 0 < k)
    (hd : 0 < d) (small : d ≤ 1/4) (nn : 0 ≤ R)
    (under : (1-d/2)*R ≤ Q) (over : Q ≤ R)
    (jl : |(∑ i, (x i)^2) / k - Q| ≤ d*Q)
    (err : ∀ i, (z i-x i)^2 ≤ d^2*R) :
    |(∑ i, (z i)^2) / k - R| ≤ 4*d*R := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  rw [← mean_sq] at jl ⊢
  have step (i) := abs_le.mp (perturbation hd (err i))
  have lo := SC.av_mono fun i => (step i).1
  have hi := SC.av_mono fun i => (step i).2
  have neg (i) : -(d * x i ^ 2 + (1+d)*d*R) =
      (-1 : ℝ) * (d * x i ^ 2 + (1+d)*d*R) := by ring
  simp only [neg, SC.av_mul, SC.av_add, SC.av_const, SC.av_sub] at lo hi
  obtain ⟨low,high⟩ := abs_le.mp jl
  have cut := mul_le_mul_of_nonneg_left over hd.le
  have main : SC.av (fun i => x i ^ 2) ≤ 5/4*R := by
    linarith only [high, over, cut, mul_le_mul_of_nonneg_right small nn]
  have first := mul_le_mul_of_nonneg_left main hd.le
  have second := mul_le_mul_of_nonneg_right
    (show 1+d ≤ 5/4 by linarith) (mul_nonneg hd.le nn)
  exact abs_le.mpr ⟨by linarith only [lo, low, under, cut, first, second],
    by linarith only [hi, high, over, cut, first, second, mul_nonneg hd.le nn]⟩

/-- Approximate edge scales enter the same signed demand used by the
algorithm. A lower approximation satisfying the displayed squared bounds
suffices. The solve can have any additive offset. -/
theorem estimate_scaled (h : G.PositiveConnected) (u v : Fin n)
    (hk : 0 < k) (pos : 0 < ε) (small : ε ≤ 1)
    (lower : ∀ e, (1-ε/8)*G.weight e ≤ a e ^ 2)
    (upper : ∀ e, a e ^ 2 ≤ G.weight e)
    (precision : 16 * (m : ℝ) * α^2 ≤ ε^2)
    (accurate : ∀ i, G.seminorm (y i - pinv h (Fin.pos u) *ᵥ signed G a (σ i)) ≤
      α * G.seminorm (pinv h (Fin.pos u) *ᵥ signed G a (σ i)))
    (jl : let f := gradient G a (voltage h u v)
      |(∑ i, (SC.proj f (σ i))^2) / k - SC.energy f| ≤ ε/4 * SC.energy f) :
    |estimate y u v - value h u v| ≤ ε * value h u v := by
  let f := gradient G a (voltage h u v)
  have under : (1-ε/4/2)*value h u v ≤ SC.energy f := by
    rw [value_eq_energy, show ε / 4 / 2 = ε / 8 by ring]
    exact gradient_energy_ge lower _
  have over : SC.energy f ≤ value h u v := by
    rw [value_eq_energy]
    exact gradient_energy_le upper _
  rw [show ε * value h u v = 4 * (ε/4) * value h u v by ring]
  refine stable (x := fun i => SC.proj f (σ i)) (z := fun i => y i u - y i v)
    hk (by positivity) (by linarith) (value_nonneg h u v) under over jl ?_
  intro i
  exact (signed_error h u v upper (signed_solves h (Fin.pos u) a (σ i)) (accurate i)).trans
    (mul_le_mul_of_nonneg_right (by linarith only [precision]) (value_nonneg h u v))

theorem estimate_accuracy (h : G.PositiveConnected) (u v : Fin n)
    (hk : 0 < k) (pos : 0 < ε) (small : ε ≤ 1)
    (precision : 16 * (m : ℝ) * α^2 ≤ ε^2)
    (accurate : ∀ i, G.Relative (demand G (σ i)) (y i) α)
    (jl : |(∑ i, (SC.proj (feature h u v) (σ i))^2) / k - SC.energy (feature h u v)| ≤
      ε/4 * SC.energy (feature h u v)) :
    |estimate y u v - value h u v| ≤ ε * value h u v := by
  refine estimate_scaled (a := roots G) (σ := σ) h u v hk pos small ?_
    (fun e => (roots_sq G e).le) precision ?_ jl
  · intro e
    rw [roots_sq]
    exact mul_le_of_le_one_left (G.nonneg e) (by linarith)
  · exact fun i => accurate i _ (signed_solves h (Fin.pos u) _ _)

end
end GraphAlgorithms.Graph.Resistance
