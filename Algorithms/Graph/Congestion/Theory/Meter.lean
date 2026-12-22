import Algorithms.Graph.Congestion.Theory.Scans

/-! Work reduction for §5.4. Prices are per record. The fair price
covers Theorem 5.9. The local price covers preparation and encodings.
Forest instructions, scans and projections are charged separately. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  (G : Network V E) (b k fair localPrice : ℕ)

def projectionCost (A : Finset V) := 4*A.card + 16*G.entryLimit A + 25

/-- Includes startup and halt, even on an empty matching in a nonempty region. -/
def forestRate := 54 + 61664*b^3

/-- T fair calls and T projections, followed by one trimming call.
Each projection applies at most T prior operators. -/
def visitBudget (A : Finset V) :=
  let T := gameRounds b k
  (T+1) * (fair*((b+4)*G.regionSize A+3) + localPrice*G.regionSize A) +
    (T+1)*(forestRate b*G.regionSize A) +
    (T+1)*(34*(b+7)*G.regionSize A) + T*T*G.projectionCost A

def rate :=
  let T := gameRounds b k
  (T+1)*(fair*(b+7)+localPrice+forestRate b+34*(b+7)) + T*T*93

def constructionBudget (n m : ℕ) :=
  rate b k fair localPrice * (b*depth b*(n+2*m))

omit [Fintype V] in
theorem projection_linear (A : Finset V) (pos : 1 ≤ G.regionSize A) :
    G.projectionCost A ≤ 93 * G.regionSize A := by
  unfold projectionCost
  have := G.entry_limit A
  have := G.induced_size A
  omega

omit [Fintype V] in
theorem visit_linear (A : Finset V) (pos : 1 ≤ G.regionSize A) :
    G.visitBudget b k fair localPrice A ≤ rate b k fair localPrice * G.regionSize A := by
  let T := gameRounds b k
  have size : (b+4)*G.regionSize A+3 ≤ (b+7)*G.regionSize A := by
    simp only [Nat.add_mul]
    omega
  apply le_trans (b := (T+1) * (fair*((b+7)*G.regionSize A)+localPrice*G.regionSize A) +
    (T+1)*(forestRate b*G.regionSize A) +
    (T+1)*(34*(b+7)*G.regionSize A) + T*T*(93*G.regionSize A))
  · dsimp only [visitBudget,T]
    have proj := G.projection_linear A pos
    gcongr
  unfold rate T
  exact le_of_eq (by ring)

variable {G b k} {ps : List (V → V)} {xs : List (Finset V)}

omit [Fintype V] in
theorem sum_budget (b k : ℕ) (pos : ∀ A ∈ xs, 1 ≤ G.regionSize A) :
    (xs.map (G.visitBudget b k fair localPrice)).sum ≤
      rate b k fair localPrice * (xs.map G.regionSize).sum := by
  induction xs with
  | nil => simp
  | cons A ys ih =>
    simp only [List.map_cons,List.sum_cons,mul_add]
    exact Nat.add_le_add (G.visit_linear b k fair localPrice A (pos A (by simp)))
      (ih fun U u => pos U (by simp [u]))

theorem Build.budget (h : G.Build b k ps xs) (g : G.Input b) (len : ps.length = b) :
    (xs.map (G.visitBudget b k fair localPrice)).sum ≤
      constructionBudget b k fair localPrice (Fintype.card V) (Fintype.card E) := by
  apply (sum_budget fair localPrice b k (fun _ m => (h.equipped g len m).1)).trans
  have work := h.work G.records
  rw [len,records_total] at work
  exact Nat.mul_le_mul_left _ work

theorem oracle_scales (pos : 0 < b) :
    let k := confidence b b
    (inverseRoot b k : ℝ) ≤ 2^60*(b:ℝ)^5 ∧
    1/tolerance (gameRounds b k) ≤ 2^38*(b:ℝ)^4 := by
  let k := confidence b b
  let T := gameRounds b k
  have ub : (T : ℝ) ≤ 86016*(b:ℝ)^2 := by exact_mod_cast rounds_le pos
  have bound : (T : ℝ)^2 ≤ 86016^2*(b:ℝ)^4 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) ub 2
    simpa only [mul_pow,← pow_mul] using h
  constructor
  · unfold inverseRoot depth
    push_cast
    change 36*(T:ℝ)^2*(192*(72*b)) ≤ _
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound
      (by norm_num : (0:ℝ) ≤ 36)) (by positivity : 0 ≤ 192*(72*(b:ℝ)))).trans
    rw [show 36*(86016^2*(b:ℝ)^4)*(192*(72*b)) =
      (36*86016^2*192*72)*(b:ℝ)^5 by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  change 1/tolerance T ≤ _
  rw [tolerance,one_div_one_div]
  linarith [show 0 ≤ (b:ℝ)^4 by positivity]

theorem oracle_parameters (pos : 0 < b) :
    let k := confidence b b
    oracleQuality b k ≤ 2^130*(b:ℝ)^12 ∧
    1/tolerance (gameRounds b k) ≤ 2^38*(b:ℝ)^4 := by
  let k := confidence b b
  have bp : (1:ℝ) ≤ b := by exact_mod_cast pos
  obtain ⟨root,inv⟩ := oracle_scales pos
  constructor
  · have q : qualityBound b k + 1 ≤ 2^57*(b:ℝ)^7 := by
      have h : qualityBound b k ≤ 2^56*(b:ℝ)^7 := (quality_bound pos).2
      linarith [one_le_pow₀ bp (n := 7)]
    unfold oracleQuality
    apply le_trans (b := 1+201*(2^57*(b:ℝ)^7)*(2^60*(b:ℝ)^5))
    · gcongr
    linarith [one_le_pow₀ bp (n := 12)]
  exact inv

end GraphAlgorithms.Congestion.Network
