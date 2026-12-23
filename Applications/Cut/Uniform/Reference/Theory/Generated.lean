import Applications.Cut.Uniform.Reference.Theory.Setup

/-! Supply the fast controller from the randomized LRW construction.
The probability here measures preparation. CertifiedRun separately
quantifies the controller's independent randomness. -/
noncomputable section
namespace UniformCut.Work
open GraphAlgorithms.Congestion Routing.Partitions Sides Observed
open GraphAlgorithms.Congestion.Network (confidence qualityBound Tape)

theorem generated_budget {n : ℕ} (hn : 2 ≤ n) :
    let b := hierarchyDepth n
    let K := qualityBound b (confidence b b)
    1 ≤ K ∧ 2*K ≤ ((bits n ^ 96 : ℕ) : ℝ) ∧ b+1 ≤ bits n ^ 96 := by
  have h := bits_two hn
  have pos : 0 < hierarchyDepth n := by unfold hierarchyDepth; omega
  obtain ⟨lo,hi⟩ := GraphAlgorithms.Congestion.Network.quality_bound pos
  refine ⟨lo,(mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2)).trans ?_,?_⟩
  · suffices 2*(2^56*hierarchyDepth n^7) ≤ bits n^96 by exact_mod_cast this
    unfold hierarchyDepth
    calc
      _ = (2*2^56*12^7)*(bits n)^7 := by ring
      _ ≤ 2^89*(bits n)^7 := Nat.mul_le_mul_right _ (by decide)
      _ ≤ (bits n)^89*(bits n)^7 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)
      _ = _ := by rw [← pow_add]
  exact (hierarchy_budget hn).2.2.trans (Nat.pow_le_pow_right (by omega) (by decide))

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {vs : List V} {es : List E} {src dst : E → V} {u : E → ℝ} {t : ℝ} {F : Side ℝ vs}

omit [DecidableEq E] [Fintype V] [Fintype E] in
def roundedNetwork (src dst : E → V) (cert : Clipping.Certificate vs es src dst u t F) :
    GraphAlgorithms.Congestion.Network V E :=
  ⟨src,dst,fun e => Rates.natR (Routing.integerCapacity vs es t u e),fun e =>
    zero_le_one.trans (by unfold Rates.natR; exact_mod_cast (Routing.integer_range cert e).1)⟩

omit [DecidableEq E] in
theorem rounded_input (g : Graph vs es src dst) (n : 2 ≤ vs.length)
    (cert : Clipping.Certificate vs es src dst u t F) :
    (roundedNetwork src dst cert).Input (hierarchyDepth vs.length) := by
  have hp := bits_two n
  refine ⟨by unfold hierarchyDepth; omega,?_,?_,?_⟩
  · intro e
    dsimp only [roundedNetwork,Rates.natR]
    exact_mod_cast (Routing.integer_range cert e).1
  · rw [card_eq_length vs g.ndV g.allV]
    suffices 4*vs.length^3 ≤ 2^hierarchyDepth vs.length by exact_mod_cast this
    calc
      _ ≤ 2^2*(2^bits vs.length)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (width _).le _)
      _ = 2^(2+bits vs.length*3) := by rw [pow_add,pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold hierarchyDepth; omega)
  have z := rounded_size g n cert
  change 4 * (∑ e, (roundedNetwork src dst cert).cap e) < _ at z
  linarith [show 0 ≤ ∑ e, (roundedNetwork src dst cert).cap e from
    Finset.sum_nonneg (fun e _ => (roundedNetwork src dst cert).nonneg e)]

theorem generated [GraphAlgorithms.Congestion.Network.FairRoutine V E] (g : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst) (hu : ∀ e, 0 < u e)
    (density : es.length ≤ vs.length^2) (c : ℕ) (p : ℕ := 0) :
    ∃ t F, ∃ cert : Clipping.Certificate vs es src dst u t F,
      let b := hierarchyDepth vs.length
      let a := confidence b b
      let K := 2 * qualityBound b a
      let d := p+96
      let H := roundedNetwork src dst cert
      SC.risk (fun tape : Tape V b a =>
        let (ps,xs) := H.generate b a tape
        let ls := levels id ps
        limit es (indices ls) K ≤ 5*(bits vs.length^d)^3 ∧
        CertifiedRun g u t F (indices ls) (test ls (card_eq_length vs g.ndV g.allV))
          K (precision vs.length d c) c ∧
        CostBound vs es src dst (Clipping.clip vs es t u) (indices ls)
          (List.finRange ls.length) (owner ls) K d c ∧
        SC.During (H.advance b a) (H.supplied b a) b ([],[]) tape ∧
        ∀ fair localPrice other, fair + localPrice ≤ bits vs.length^(p+32) →
          other ≤ (vs.length+es.length)*bits vs.length^(p+95) →
          other + (xs.map (H.visitBudget b a fair localPrice)).sum ≤
            (vs.length+es.length)*bits vs.length^d) ≤ 1/2^b := by
  obtain ⟨t,F,cert,_⟩ := RealCut.reference_game g n conn hu density
  refine ⟨t,F,cert,?_⟩
  let b := hierarchyDepth vs.length
  let a := confidence b b
  let H := roundedNetwork src dst cert
  have input := rounded_input g n cert
  apply le_trans _ input.approximator
  apply SC.risk_mono
  rintro tape ⟨history,_,_,_,provision,work⟩
  let ps := (H.generate b a tape).1
  have len : ps.length = b := GraphAlgorithms.Congestion.Network.generate_length _
  have size := card_eq_length vs g.ndV g.allV
  have route := routes (levels id ps) (G := H) size g _ (fun _ => history.routes input len)
  obtain ⟨lo,top,num⟩ := generated_budget n
  have scale : bits vs.length^96 ≤ bits vs.length^(p+96) :=
    Nat.pow_le_pow_right (bits_pos _) (by omega)
  have levelsBound : (List.finRange (levels id ps).length).length ≤ bits vs.length^(p+96) := by
    simpa only [List.length_finRange,levels_length,len] using num.trans scale
  obtain ⟨cap,run,bill⟩ := fast g n conn hu cert _ _ _ (indices_ne (by omega))
    lo _ _ (layout _ size) route (p+96) c (by omega) (top.trans (by exact_mod_cast scale)) levelsBound
  refine ⟨cap,run,bill,provision,?_⟩
  intro fair localPrice other price extra
  have setup := work fair localPrice
  rw [size,card_eq_length es g.ndE g.allE] at setup
  exact (Nat.add_le_add_left setup other).trans (setup_budget n price extra)

end UniformCut.Work
