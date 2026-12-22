import Algorithms.Graph.FairFlow.Theory.Response
import Algorithms.Foundations.Optimization.Weights

/-! Signed normalized imbalance tests and their transpose. Zero
boundaries have zero readout. The range proof ensures the original
imbalance actually vanishes on each such test. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms.Order
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {I : Type} [Fintype I] (G : Network V E) (C : I → Finset V)

def signOf (b : Bool) : ℝ := if b then 1 else -1

def readout (d : V → ℝ) (j : I × Bool) :=
  signOf j.2 * (∑ v ∈ C j.1, d v) / (2*G.cut (C j.1))

def prices (w : I × Bool → ℝ) (v : V) :=
  ∑ j, if v ∈ C j.1 then w j * signOf j.2 / (2*G.cut (C j.1)) else 0

def InRange (d : V → ℝ) := ∀ i, |∑ v ∈ C i, d v| ≤ 2*G.cut (C i)

def Small (d : V → ℝ) (u : ℝ) := ∀ i, |∑ v ∈ C i, d v| ≤ u*G.cut (C i)

theorem prices_eq (w : I × Bool → ℝ) (d : V → ℝ) :
    (∑ j, w j * G.readout C d j) = ∑ v, G.prices C w v * d v := by
  simp only [prices,sum_mul]
  rw [sum_comm (s := (univ : Finset V))]
  apply sum_congr rfl
  intro j _
  simp only [ite_mul,zero_mul,sum_ite_mem,univ_inter,← mul_sum,readout]
  ring

variable {G C} {d : V → ℝ}

omit [Fintype V] [Fintype I] in
theorem InRange.unit (h : G.InRange C d) (j : I × Bool) : |G.readout C d j| ≤ 1 := by
  have s : |signOf j.2| = 1 := by unfold signOf; split <;> simp
  have nn := G.cut_nonneg (C j.1)
  rw [readout,abs_div,abs_mul,s,one_mul,abs_of_nonneg (by positivity : 0 ≤ 2 * G.cut (C j.1))]
  rcases nn.eq_or_lt with z|pos
  · simp [← z]
  exact (div_le_one (by positivity)).mpr (h _)

omit [Fintype V] [Fintype I] in
theorem InRange.small {u : ℝ} (h : G.InRange C d)
    (bd : ∀ j, G.readout C d j ≤ u) : G.Small C d (2*u) := by
  intro i
  rcases (G.cut_nonneg (C i)).eq_or_lt with z|pos
  · simpa [← z] using h i
  have t := bd (i,true)
  have f := bd (i,false)
  simp [readout,signOf,div_le_iff₀ (by positivity : 0 < 2*G.cut (C i))] at t f
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def blend {J : Type} (n : ℕ) (x y : J → ℝ) (j : J) := (n*x j+y j)/(n+1:ℝ)

theorem blend_eq {J : Type} (n : ℕ) (x y : J → ℝ) (j : J) :
    ((n:ℝ)+1)*blend n x y j = n*x j + y j := mul_div_cancel₀ _ (by positivity)

omit [Fintype V] [Fintype I] in
theorem readout_affine (G : Network V E) (C : I → Finset V) (n : ℕ) (x y z : V → ℝ)
    (eq : ∀ v, ((n:ℝ)+1) * z v = n*x v + y v) (i : I × Bool) :
    ((n:ℝ)+1)*G.readout C z i = n*G.readout C x i + G.readout C y i := by
  have h := sum_congr (s₁ := C i.1) rfl (fun v _ => eq v)
  rw [← mul_sum,sum_add_distrib,← mul_sum] at h
  unfold readout
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,mul_left_comm ((n:ℝ)+1),h]
  ring

omit [Fintype V] in
theorem net_blend (G : Network V E) (n : ℕ) (x y : E → ℝ) (v : V) :
    ((n:ℝ)+1)*G.net (blend n x y) v = n*G.net x v + G.net y v := by
  simp only [net,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm ((n:ℝ)+1),blend_eq,mul_add,mul_left_comm (G.column i v)]

omit [DecidableEq V] [Fintype E] [Fintype V] in
theorem Bounded.blend {k : ℝ} {n : ℕ} {x y : E → ℝ}
    (hx : n ≠ 0 → G.Bounded x k) (hy : G.Bounded y k) :
    G.Bounded (Network.blend n x y) k := by
  by_cases hn : n = 0
  · intro i
    simpa [Network.blend,hn] using hy i
  intro i
  rw [Network.blend,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1),
    div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)]
  apply (abs_add_le _ _).trans
  rw [abs_mul,Nat.abs_cast]
  linarith [mul_le_mul_of_nonneg_left (hx hn i) (Nat.cast_nonneg (α := ℝ) n),hy i]

end GraphAlgorithms.Congestion.Network
