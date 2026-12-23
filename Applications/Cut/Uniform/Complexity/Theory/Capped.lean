/-
  Transfer to a numerical implementation with auxiliary solver randomness.
  The implementation need only produce a valid trace when setup and the
  capped trials work and the inputs have the prescribed magnitude.
-/
import Applications.Cut.Uniform.Trials.Theory.Retries
import Applications.Cut.Uniform.Reference.Theory.Results

noncomputable section
namespace UniformCut.Work
open RealCut Observed CutCertificate Sides MeasureTheory
variable {V E I L Ω : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {vs : List V} {es : List E} {src dst : E → V} {u : E → ℝ} {t : ℝ} {F : Side ℝ vs}

omit [DecidableEq E] in
theorem risk_per_call (G : Graph vs es src dst) (n : 2 ≤ vs.length)
    (cert : Clipping.Certificate vs es src dst u t F) (d a : ℕ) (s : Plan G) :
    let r := precision vs.length d a
    (drawLaw V Cauchy.law).real
      {z | Unsafe s (batch V r) z ∨ Oversized (batch V r) (cap r) z} ≤ 4 * share r := by
  let r := precision vs.length d a
  have b : bits vs.length ≤ r := precision_ge _ _ _
  have hr : 7 ≤ r := by
    have := Nat.mul_le_mul (show 4 ≤ 3*d+a+4 by omega) (bits_two n)
    exact le_trans (by norm_num : 7 ≤ 4*2) this
  have hm : 0 < es.length := by
    have h := Clipping.edges cert
    rw [count, count_list] at h
    exact_mod_cast h
  have den := cert.length_bound
  have draw : Sampling (batch V r) (drawLaw V Cauchy.law) := sampling Cauchy.standard _ _ _ _
  have sp := share_pos r
  obtain ⟨pos,sep,fail⟩ := Observed.parameters vs.length es.length 1 (batch V r)
    (share r) (by omega) sp (power_budget b) (accuracy_budget r)
    (by simpa only [batch, probes, List.length_range] using probe_budget hm den b)
  simp only [Nat.cast_one,one_mul] at fail
  have h := one_call s draw sp.le pos sep
  rw [card_eq_length es G.ndE G.allE] at h
  have large := oversized draw (show 1 ≤ cap r from one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ)))
  have len : (batch V r).js.length = 72*r := by simp only [batch,probes,List.length_range]
  rw [card_eq_length vs G.ndV G.allV,len] at large
  have first : (drawLaw V Cauchy.law).real {z | Unsafe s (batch V r) z} ≤ 3 * share r :=
    (measureReal_mono (fun z hz => unsafe_bad s _ z hz)).trans (h.trans fail)
  exact ((measureReal_union_le _ _).trans (add_le_add first
    (large.trans (size_per_call b hr)))).trans_eq (by change _ = 4 * share r; ring)

variable [MeasurableSpace Ω]

abbrev randomLaw (V : Type) (ρ : Measure Ω) :=
  ρ.prod (tapeLaw (drawLaw V Cauchy.law))

set_option maxHeartbeats 800000 in
/-- An interface for arbitrary adaptive approximate solves. The extra
    random source ρ can drive the solver and the clock. Conditioning on it
    must leave the controller causal with respect to the draw tape. -/
theorem capped (G : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst) (hu : ∀ e, 0 < u e)
    (cert : Clipping.Certificate vs es src dst u t F)
    (is : List I) (test : I → Side ℝ vs) (K : ℝ) (ne : is ≠ []) (hK : 1 ≤ K)
    (ls : List L) (owner : L → V → Option I) (lay : SparseTests.Layout vs is test ls owner)
    (route : Routing.Routes vs es
      (fun e => Rates.natR (Routing.integerCapacity vs es t u e)) src dst test K)
    (d c : ℕ) (hd : 1 ≤ d) (top : 2*K ≤ ((bits vs.length ^ d : ℕ) : ℝ))
    (levels : ls.length ≤ bits vs.length ^ d) (ρ : Measure Ω) [IsProbabilityMeasure ρ] :
    let a := c+2
    let r := precision vs.length d a
    let N := limit es is (2*K)
    let Q := Retry.slots vs.length d a
    let k := Retry.attempts vs.length d a
    let μ := randomLaw V ρ
    ∃ i : I, (∀ j, value vs es (Clipping.clip vs es t u) src dst (test i) ≤
          value vs es (Clipping.clip vs es t u) src dst (test j)) ∧
    ∀ (A : Retry.Trials (Ω × (ℕ → Draw V))) (clock : ℕ) (setup : Set (Ω × (ℕ → Draw V)))
      (plans : Ω → (ℕ → Draw V) → ℕ → Plan G)
      (out : Ω × (ℕ → Draw V) → Option (Side ℝ vs)),
      0 < clock → A.Guarantees clock μ Q k → μ.real setup ≤ ((vs.length:ℝ)^a)⁻¹ →
      (∀ x z z' j, (∀ l, j < l → l < N → z l = z' l) → plans x z j = plans x z' j) →
      MeasurableSet {x | ¬ Success vs es src dst u F (out x) ∧
        x ∉ setup ∧ x ∉ A.exhausted clock Q k} →
      (∀ x, x ∉ setup → (∀ j, j < Q → x ∈ A.issued j →
          ∃ l < k, A.time j l x ≤ 4*clock ∧ A.valid j l x) →
        ¬ Huge V N r x.2 →
        Program G (Clipping.clip vs es t u) is test (2*K) i (batch V r) id
          (fun j => (plans x.1 x.2 j,x.2 j)) (out x)) →
      μ.real {x | ¬ Success vs es src dst u F (out x)} ≤ ((vs.length:ℝ)^c)⁻¹ := by
  intro a r N Q k μ
  have den := cert.length_bound
  have low : 1 ≤ 2*K := by linarith
  have calls := layout_limit G lay hd den ne low top levels
  have cov := Routing.clipped G conn cert is ne lay.allI (show 0 ≤ K by linarith) route
  obtain ⟨i,best,safe⟩ := safe_run G n conn hu cert is test (2*K) ne lay.allI low cov
  refine ⟨i,best,?_⟩
  intro A clock setup plans out pos g hs causal meas run
  let bad := {x | ¬ Success vs es src dst u F (out x) ∧ x ∉ setup ∧ x ∉ A.exhausted clock Q k}
  have p : (0:ℝ) < vs.length := by exact_mod_cast (show 0 < vs.length by omega)
  have prob : μ.real bad ≤ ((vs.length:ℝ)^a)⁻¹ := by
    refine fresh_bound (μ:=μ) id (ρ:=ρ) (ν:=tapeLaw (drawLaw V Cauchy.law))
      ⟨measurable_id.aemeasurable, Measure.map_id⟩ bad meas _ (by positivity) ?_
    intro x
    have room : (4:ℝ)*N*(vs.length:ℝ)^a ≤ 2^r := by
      exact_mod_cast ample (c:=a) n
        (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=bits vs.length)).le d) calls
    have total : (N:ℝ)*(4*share r) ≤ ((vs.length:ℝ)^a)⁻¹ := by
      rw [share]
      field_simp
      linarith
    refine le_trans (Tape.adaptive (fun s z => Unsafe s (batch V r) z ∨
      Oversized (batch V r) (cap r) z) _ (mul_nonneg (by norm_num) (share_pos r).le)
      (risk_per_call G n cert d a) N (plans x) (causal x) _
      (meas.preimage (measurable_const.prodMk measurable_id)) ?_) total
    intro z good fail
    obtain ⟨wrong,start,done⟩ := fail
    have trace := run (x,z) start (A.accepted clock done)
      (fun ⟨j,hj,hz⟩ => good j hj (.inr hz))
    exact wrong (safe _ _ (replay trace) (fun j hj h => good j hj (.inl h)))
  refine (measureReal_mono ?_).trans (Retry.joint A pos n g bad setup prob hs)
  intro x wrong
  by_cases h : x ∈ A.exhausted clock Q k
  · exact .inr h
  by_cases b : x ∈ setup
  · exact .inl (.inr b)
  exact .inl (.inl ⟨wrong,b,h⟩)

end UniformCut.Work
