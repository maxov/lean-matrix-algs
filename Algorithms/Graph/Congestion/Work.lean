import Algorithms.Graph.Congestion.Construction

/-! LRW §5.4 and §6 with explicit polynomial prices. The fair routine
can have any fixed polynomial dependence on quality, inverse accuracy
and bit length. The local price covers representation and preparation
of the individual kernel calls. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset SC
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  (G : Network V E) (b : ℕ) (fee : FairFee V) (C p : ℕ)

/-- The cost assumption of the external fair-cut routine (Theorem 5.9).
X and Y are positive integral upper bounds on quality and inverse accuracy. -/
def PolynomialFee :=
  ∀ (qs : List (V → V)) (U : Finset V) (c : Option Bool → V → ℝ) nn N (δ K : ℝ) (X Y : ℕ),
    G.Ready U c nn qs K N → 1 ≤ X → K ≤ X → 0 < δ → δ ≤ 1 → 1/δ ≤ Y →
      fee qs U c (1+δ) ≤ C*(b*X*Y)^p*N

def fairPrice := C * (2^168)^p * b^(17*p)

variable {G b fee C p} {H D q : ℕ}

theorem PolynomialFee.price (h : G.PolynomialFee b fee C p) (pos : 0 < b) :
    G.Priced b (confidence b b) fee (fairPrice b C p) := by
  intro qs U c nn N δ ready _ _ _ lo hi
  have tol : 0 < tolerance (gameRounds b (confidence b b)) := by
    unfold tolerance gameRounds confidence
    positivity
  obtain ⟨hk,hy⟩ := oracle_parameters pos
  have quality : oracleQuality b (confidence b b) ≤ ((2^130*b^12 : ℕ) : ℝ) := by exact_mod_cast hk
  have inv : 1/δ ≤ ((2^38*b^4 : ℕ) : ℝ) :=
    (one_div_le_one_div_of_le tol lo).trans (by exact_mod_cast hy)
  have eq : C*(b*(2^130*b^12)*(2^38*b^4))^p = fairPrice b C p := by
    rw [show b*(2^130*b^12)*(2^38*b^4) = 2^168*b^17 by ring,
      mul_pow,← pow_mul b,← mul_assoc]
    rfl
  rw [← eq]
  exact h _ _ _ nn _ _ _ _ _ ready (Nat.one_le_iff_ne_zero.mpr (by positivity)) quality (tol.trans_le lo) hi inv

theorem construction_linear (pos : 0 < b) (F H n m : ℕ) :
    constructionBudget b (confidence b b) F H n m ≤ 2^56*(F+H+b)*b^6*(n+2*m) := by
  let T := gameRounds b (confidence b b)
  have top : T ≤ 86016*b^2 := rounds_le pos
  have rounds : T+1 ≤ 86017*b^2 := by have := Nat.one_le_pow 2 b pos; omega
  have phase : F*(b+7)+H+forestRate b+34*(b+7) ≤ 62000*(F+H+b)*b^2 := by
    have h : b+7 ≤ 8*b^2 := by have := Nat.le_self_pow (by decide : 2 ≠ 0) b; omega
    have fixed : 54+34*(b+7) ≤ 330*b^3 := by
      have := Nat.le_self_pow (by decide : 3 ≠ 0) b
      omega
    have localFee := Nat.le_mul_of_pos_right H (Nat.one_le_pow 2 b pos)
    rw [mul_comm H] at localFee
    have external := Nat.mul_le_mul_left F h
    unfold forestRate
    ring_nf at external ⊢
    omega
  have base : rate b (confidence b b) F H ≤ 2^49*(F+H+b)*b^4 := by
    have := Nat.pow_le_pow_right pos (by decide : 4 ≤ 5)
    apply (Nat.add_le_add (Nat.mul_le_mul rounds phase)
      (Nat.mul_le_mul_right 93 (Nat.mul_le_mul top top))).trans
    ring_nf
    omega
  unfold constructionBudget depth
  apply (Nat.mul_le_mul_right _ base).trans
  ring_nf
  omega

/-- A coefficient times a fixed power of the input bit length.
For capacities in [1,W] and m ≤ n² use `input_bounded` and `sizeBits n W`. -/
def workBound (b C p D q n m : ℕ) :=
  2^56 * (C*(2^168)^p + D + 1) * b^(max (max (17*p) q) 1 + 6) * (n+2*m)

theorem polynomial_work (pos : 0 < b) (localBound : H ≤ D*b^q) (C p n m : ℕ) :
    constructionBudget b (confidence b b) (fairPrice b C p) H n m ≤ workBound b C p D q n m := by
  apply (construction_linear pos _ _ _ _).trans
  have ub : fairPrice b C p + H + b ≤ (C*(2^168)^p+D+1)*b^(max (max (17*p) q) 1) := by
    rw [add_mul,add_mul,one_mul,fairPrice]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos
      ((le_max_left _ _).trans (le_max_left _ _)))) (localBound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos
      ((le_max_right _ _).trans (le_max_left _ _)))))) (Nat.le_self_pow (by omega) b)
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ub))).trans
  unfold workBound
  rw [pow_add]
  exact le_of_eq (by ring)

variable [FairRoutine V E] {w : ℕ}

theorem Input.nearly_linear (g : G.Input b) (oracle : G.PolynomialFee b fee C p)
    (localBound : H ≤ D*b^q)
    (wide : projectionWidth (Fintype.card V) (Fintype.card E) ≤ w) :
    let k := confidence b b
    risk (fun t : Tape V b k =>
      G.Approximates (levels id (G.generate b k t).1) (qualityBound b k) ∧
      qualityBound b k ≤ 2^56*(b:ℝ)^7 ∧
      ∃ cost, G.ConstructionRun b k w fee H t cost ∧
        cost ≤ workBound b C p D q (Fintype.card V) (Fintype.card E)) ≤ 1/2^b := by
  apply le_trans _ (g.metered H (oracle.price g.pos) wide)
  apply risk_mono
  rintro t ⟨approx,quality,cost,run,le⟩
  exact ⟨approx,quality,cost,run,le.trans (polynomial_work g.pos localBound _ _ _ _)⟩

/-- §6 with the execution charge of the same sampled hierarchy that
is supplied to the solver. Multiplying the bill by ε makes the single
inverse-accuracy factor explicit. -/
theorem Input.metered_flow {s t : V} {ε J : ℝ} {solve : List (V → V) → ℝ → FlowResult E}
    (g : G.Input b) (oracle : G.PolynomialFee b fee C p) (localBound : H ≤ D*b^q)
    (wide : projectionWidth (Fintype.card V) (Fintype.card E) ≤ w)
    (he : 0 < ε) (hj : 0 ≤ J) (solver : G.Solver s t ε J solve) :
    let k := confidence b b
    let n := Fintype.card V
    let m := Fintype.card E
    risk (fun u : Tape V b k =>
      let ps := levels id (G.generate b k u).1
      let ans := solve ps (qualityBound b k)
      G.ApproxMax s t ε ans.value ans.flow ∧
      ∃ a, G.ConstructionRun b k w fee H u a ∧
        ε*(a + ans.work : ℕ) ≤ ε*workBound b C p D q n m +
          J*(2^56*(b:ℝ)^7)*((b+1:ℝ)*n + m)) ≤ 1/2^b := by
  apply le_trans _ (g.nearly_linear oracle localBound wide)
  apply risk_mono
  rintro u ⟨approx,quality,a,run,le⟩
  obtain ⟨feasible,work⟩ := solver _ _ (quality_bound g.pos).1 approx
  refine ⟨feasible,a,run,?_⟩
  rw [memberships_eq,levels_length,generate_length,card_univ] at work
  push_cast at work
  rw [Nat.cast_add,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) he.le)
    (work.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left quality hj) (by positivity)))

end GraphAlgorithms.Congestion.Network
