import Applications.Cut.Nonuniform.Solver.Theory.Interior

/-! Minimize capacity over the bounded relaxation. The final rational
normalization gives demand exactly one and can only decrease capacity. -/
namespace SC.Solver
open MatrixAlgorithms.SDP MatrixAlgorithms.Ellipsoid Form Pattern
variable {n : ℕ} (C D : Fin n → Fin n → ℚ) (B : ℚ)

def objective := (-1:ℚ) • score C B

def solve (ε : ℚ) : Option (Fin n → Fin n → ℚ) :=
  (System.maximize (system D B) (objective C B).2 (cap n * B)
    (1 / System.weight (system D B)) ε).map fun z => normalizeGram D ((gram n B).read z)

theorem objective_val (x : Pattern.Array n ℝ) :
    val (objective C B) x = -cost (realWeights C) (gramMetric ((gram n B).read x)) := by
  rw [objective,val_smul,score_val]; simp

private theorem normalize (hc : ∀ x y, 0 ≤ C x y) (z : Pattern.Array n ℚ)
    (ok : System.Feasible (system D B) (embed z)) :
    let Q := (gram n B).read z
    Ready D (normalizeGram D Q) ∧
    (gramCost C (normalizeGram D Q):ℝ) ≤
      cost (realWeights C) (gramMetric ((gram n B).read (embed z))) := by
  let Q := (gram n B).read z
  obtain ⟨demand,core,tri⟩ := (feasible D B _).mp ok
  have psd := ((gram n B).feasible _).mp core |>.1
  have posQ : (Q.map (Rat.castHom ℝ)).PosSemidef := by rwa [read_embed] at psd
  obtain ⟨sym,quad⟩ := (posSemidef_iff _).mp posQ
  have eq : gramMetric ((gram n B).read (embed z)) = gramDist Q := by
    rw [read_embed]
    ext i j
    simp [gramMetric,gramDist,Q]
  rw [eq] at demand tri ⊢
  have pos : 0 < cost (realWeights D) (gramDist Q) := zero_lt_one.trans_le demand
  refine ⟨normalizeGram_ready D Q ?_ ?_ tri pos,?_⟩
  · intro i j
    exact Rat.cast_injective (α := ℝ) (sym i j)
  · intro f
    apply Rat.cast_nonneg (K := ℝ) |>.mp
    simpa using quad (fun i => (f i:ℝ))
  · rw [gramCost_cast,normalizeGram_dist,cost_div]
    apply div_le_self _ demand
    rw [←eq]
    exact cost_nonneg (realWeights_nonneg hc) (metric_nonneg psd)

/-- Every real feasible comparator in the box bounds the rational
normalized output's capacity up to the requested additive tolerance.
The diagonal witness scale T appears only in the proof. -/
theorem solve_spec {B T ε : ℚ} (hc : ∀ x y, 0 ≤ C x y) (hd : ∀ x y, 0 ≤ D x y)
    (ht : 1 ≤ T) (hb : T+1 ≤ B) (hxy : ∃ x y, x ≠ y ∧ 1 ≤ T*D x y) (he : 0 < ε) :
    ∃ Q, solve C D B ε = some Q ∧ Ready D Q ∧
      ∀ M : Fin n → Fin n → ℝ, (Matrix.of M).PosSemidef → (∀ i j, |M i j| ≤ B) →
        (∀ i j k, gramMetric M i k ≤ gramMetric M i j + gramMetric M j k) →
        1 ≤ cost (realWeights D) (gramMetric M) →
        (gramCost C Q : ℝ) ≤ cost (realWeights C) (gramMetric M) + ε := by
  obtain ⟨u,inside⟩ := seed hd ht hb hxy
  have outer' : OuterBound (System.Feasible (system D B)) ((cap n * B : ℚ):ℝ) := by
    rw [Rat.cast_mul]
    exact outer D B
  obtain ⟨z,run,ok,best⟩ := System.maximize_margin (system D B) (objective C B).2
    (mul_pos (cap_pos n) (by linarith)) zero_lt_one he outer'
    (show System.Margin _ ((1:ℚ):ℝ) u by simpa using inside)
  obtain ⟨ready,le⟩ := normalize C D B hc z ok
  refine ⟨_,by rw [solve,run,Option.map_some],ready,fun M pos bound tri demand => le.trans ?_⟩
  have cmp := best _ (lift D B pos bound tri demand)
  have src := objective_val C B (flatten (Matrix.of M))
  rw [recover B pos] at src
  have dst := objective_val C B (embed z)
  unfold val at src dst
  change _ ≤ cost (realWeights C) (gramMetric (Matrix.of M)) + ε
  linarith only [cmp,src,dst]

end SC.Solver
