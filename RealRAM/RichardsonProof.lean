import RealRAM.Richardson
import RealRAM.Shared

namespace RealRAM.Richardson
noncomputable section
open Operator Matrix
variable {n : ℕ} {F G : Family}

def l2 (x : Vec n) := Real.sqrt (dotProduct x x)

def Contract (A B : Vec n →ₗ[ℝ] Vec n) (η ρ : ℝ) :=
  0 ≤ ρ ∧ ρ < 1 ∧ ∀ v, l2 (v - η • B (A v)) ≤ ρ * l2 v

theorem convergence (A B : Vec n →ₗ[ℝ] Vec n) (b x z : Vec n) (η ρ : ℝ)
    (sol : A z = b) (h : Contract A B η ρ) (k : ℕ) :
    l2 (richardson A B b x η k - z) ≤ ρ^k * l2 (x-z) := by
  subst b
  unfold richardson
  induction k with
  | zero => simp
  | succ i ih =>
    have step (u : Vec n) : u + η • B (A z - A u) - z = u - z - η • B (A (u-z)) := by
      rw [map_sub A,← neg_sub (A u) (A z),map_neg,smul_neg]
      abel
    rw [Function.iterate_succ_apply',step,pow_succ',mul_assoc]
    exact (h.2.2 _).trans (mul_le_mul_of_nonneg_left ih h.1)

theorem diagonalHalf (d : Vec n) (pos : ∀ i, 0 < d i) :
    Contract ((diag 0).action ⟨rfl,d⟩) ((diag 5).action ⟨rfl,fun i => 1 / d i⟩)
      (1/2) (1/2) := by
  refine ⟨by norm_num,by norm_num,fun v => ?_⟩
  have cancel : (diag 5).action (c := n) ⟨rfl,fun i => 1 / d i⟩
      ((diag 0).action ⟨rfl,d⟩ v) = v := by
    ext i
    change (Matrix.diagonal (fun i => 1 / d i) *ᵥ (Matrix.diagonal d *ᵥ v)) i = _
    rw [Matrix.mulVec_diagonal,Matrix.mulVec_diagonal,← mul_assoc,div_mul_cancel₀ _ (pos i).ne',one_mul]
  rw [cancel,show v - (1/2 : ℝ) • v = (1/2 : ℝ) • v by ext; simp; ring]
  unfold l2
  rw [show dotProduct ((1/2 : ℝ) • v) ((1/2 : ℝ) • v) = (1/2 : ℝ)^2 * dotProduct v v by
        simp only [dotProduct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intros
        ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]

variable (S : System F G)

/-- The solution and contraction are quantified only in the postcondition. -/
def approximate (z : Input F G) (y : Packed) :=
  ∃ v : Vec z.n, y = ⟨z.n,v⟩ ∧ ∀ x ρ, S.A.action z.a x = z.b →
    Contract (S.A.action z.a) (S.B.action z.d) z.η ρ → l2 (v-x) ≤ ρ^z.k * l2 (z.x-x)

def approximation : Algorithm (inputs S) outputs (approximate S)
    (construct S).time (construct S).writes false :=
  (construct S).impl.view _ _ (by
    rintro z _ s t _ _ rfl h
    exact ⟨_,⟨_,rfl,fun x ρ hx hc => convergence _ _ _ _ _ _ _ hx hc _⟩,h⟩)

def denseSystem : System Dense.Mat Diag where
  A := dense 0
  B := diag 5
  joint {n} a d k :=
    ⟨fun _ i => if i = 3 then k else n,pad (Dense.flat a),pad d.values,
      rfl,rfl,rfl,pad_val _,pad_val _⟩

def sparseSystem : System Bilinear.Entries Diag where
  A := sparse 0
  B := diag 5
  joint := by
    intro n a d k
    obtain ⟨m,v,hr,hc,hm,hx,hy,hv⟩ := Bilinear.sparse.total a
    exact ⟨fun b i => if b = 0 ∧ i = 3 then k else m b i,v,pad d.values,
      hr,hc,rfl,⟨hm,hx,hy,hv⟩,pad_val _⟩

def denseTime (z : Input Dense.Mat Diag) :=
  budget z (3 + z.n * (3 + (3 + z.n * 17) + 2)) (3 + z.n * 9)

def sparseTime (z : Input Bilinear.Entries Diag) :=
  budget z (3 + z.n * 5 + (3 + z.a.m * 15)) (3 + z.n * 9)

theorem denseWithin :
    ComputableWithin (inputs denseSystem) outputs (GraphOf (solve denseSystem)) denseTime :=
  (construct denseSystem).within (fun z => envelope denseSystem z _ _ (fun _ _ => le_rfl) (fun _ _ => le_rfl))

theorem sparseWithin :
    ComputableWithin (inputs sparseSystem) outputs (GraphOf (solve sparseSystem)) sparseTime :=
  (construct sparseSystem).within (fun z => envelope sparseSystem z _ _ (fun _ _ => le_rfl) (fun _ _ => le_rfl))

end
end RealRAM.Richardson
