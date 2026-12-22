/-
  A causal controller for random real tapes. Rounding uses a single mesh,
  fixed before the first call. An exact solve with the rounded right side
  gives a certified inexact solve on the original input. The output event
  is measurable because the finite rounded tape has a countable range.
-/
import Algorithms.Cut.Uniform.Trials.Theory.TapeRisk
import Algorithms.Cut.Uniform.Rounding.Theory.Grid
import Algorithms.Cut.Uniform.Rounding.Theory.Quantized
import Algorithms.Cut.Uniform.Rounding.Theory.Conditioning

noncomputable section
namespace UniformCut.Tape
open RealCut CutCertificate Sides Observed MeasureTheory

variable {V E T I R : Type} [DecidableEq V] {vs : List V} {es : List E}
  {src dst : E → V} {G : Graph vs es src dst} {u : E → ℝ}
  {q J : ℕ} {τ ε : ℝ}

def rounded (vs : List V) (q : ℕ) (ε : ℝ) (d : ℕ → Draw V) :=
  fun k => Grid.snap vs q ε (d k)

namespace Engine
variable (B : Engine G R T)

/-- Quantization supplies the local certificates for the shared replay proof. -/
theorem snapped_sound (N : ℕ) (c : State vs R T) (d : ℕ → Draw V) (l : ℕ → Plan G)
    (pos : 0 < ε) (tol : ε ≤ τ)
    (edge : ∀ c e, (B.plan c).x.w e * ε ≤ (B.plan c).x.c e)
    (agree : ∀ i, i < N → l i = B.plans (probes V q J τ) N c (rounded vs q ε d) i) :
    Replay G B.js B.q B.u B.base B.K (probes V q J τ) (fun j => (l j,d j))
      c.w c.labels c.X N (B.output (probes V q J τ) N c (rounded vs q ε d)) := by
  refine B.sound _ N c d (rounded vs q ε d) l ?_ agree
  intro c k no
  exact Grid.quantized B.n (B.plan c) (d k) _ no pos.le tol (edge c)
    (by rw [← sq]; exact Grid.normal vs q pos (d k))
    (by intro j hj; rw [← sq]; exact Grid.probe vs q pos (d k) j hj)

end Engine

def accuracy (vs : List V) (es : List E) (τ : ℝ) : ℝ :=
  min τ (Conditioning.probeDen (count ℝ vs) (count ℝ es))⁻¹

variable [DecidableEq E] {t : ℝ} {F : Side ℝ vs}

/-- The same tolerance is valid for every state reachable at every scale,
    including states that follow arbitrarily inaccurate random estimates. -/
theorem uniform_error (G : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst) (cert : Clipping.Certificate vs es src dst u t F)
    (is : List I) (test : I → Side ℝ vs) (ne : is ≠ []) (pos : 0 < τ)
    (B : Engine G (E ⊕ I) T)
    (bj : B.js = tests es is)
    (bq : B.q = Persistent.tests vs es src dst (Clipping.clip vs es t u) test)
    (bu : B.u = Clipping.clip vs es t u) (bb : B.base = uniform es) :
    0 < accuracy vs es τ ∧
    ∀ c e, (B.plan c).x.w e * accuracy vs es τ ≤ (B.plan c).x.c e := by
  have np : 0 < count ℝ vs := zero_lt_one.trans_le (Clipping.vertices F)
  have mp : 0 < count ℝ es := zero_lt_one.trans_le (Clipping.edges cert)
  have positive : 0 < accuracy vs es τ := by
    unfold accuracy Conditioning.probeDen Conditioning.wMax Conditioning.aMax
      Conditioning.cMax Conditioning.cDen Conditioning.spread
    positivity
  refine ⟨positive,?_⟩
  have nonempty : B.js ≠ [] := by rw [bj]; simp [tests,ne]
  have qu : ∀ j, total es (B.q j) = 1 := by
    rw [bq]
    intro j
    cases j with
    | inl a =>
      have h := Game.point es (fun _ => (1:ℝ)) a G.ndE
      simpa only [Persistent.tests, Game.tests, mul_one, ite_eq_left (G.allE a)] using h
    | inr i =>
      have cp := Clipping.positive cert
      exact (Current.concrete_law es (Start.cut vs es (Clipping.clip vs es t u) src dst (test i))
        _ src dst (fun e => (cp e).le) (Start.normal G conn cp (test i))).unit
  intro c
  obtain ⟨prices,call⟩ := B.ready c
  rw [bu,bb] at call
  have box := Conditioning.of_call G n conn cert nonempty c.positive B.nonneg qu call
  exact (Conditioning.probe np mp box).2 _ positive.le (min_le_right _ _)

/-- Expose the same controller and output to both the probabilistic and
    operation-counting arguments. -/
def Produced (G : Graph vs es src dst) (u : E → ℝ)
    (is : List I) (test : I → Side ℝ vs) (K : ℝ)
    (i : I) (q J : ℕ) (τ : ℝ) (out : (ℕ → Draw V) → Option (Side ℝ vs)) : Prop :=
  ∃ B : Engine G (E ⊕ I) (Labels es is K),
    B.js = tests es is ∧ B.q = Persistent.tests vs es src dst B.u test ∧
    B.u = u ∧ B.base = uniform es ∧ B.K = K ∧
    ∀ d, out d = B.output (probes V q J τ) (limit es is K)
      (initial es is test K i) (rounded vs q (accuracy vs es τ) d)

variable [Fintype V]

/-- Compilation into a measurable random-tape policy. The action is
    deterministic on the rounded tape. Its validity is proved relative
    to the original real-valued draws. -/
theorem compiled (G : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst) (cert : Clipping.Certificate vs es src dst u t F)
    (is : List I) (test : I → Side ℝ vs) (K : ℝ)
    (ne : is ≠ []) (allI : ∀ i, i ∈ is) (hK : 1 ≤ K)
    (i : I) (q J : ℕ) (pos : 0 < τ) :
    ∃ (plans : (ℕ → Draw V) → ℕ → Plan G) (out : (ℕ → Draw V) → Option (Side ℝ vs)),
      (∀ d d' k, (∀ j, k < j → j < limit es is K → d j = d' j) → plans d k = plans d' k) ∧
      (∀ d, Program G (Clipping.clip vs es t u) is test K i (probes V q J τ) id
        (fun j => (plans d j,d j)) (out d)) ∧
      Produced G (Clipping.clip vs es t u) is test K i q J τ out ∧
      (∀ P : Option (Side ℝ vs) → Prop, MeasurableSet {d | P (out d)}) := by
  classical
  obtain ⟨B,bj,bq,bu,bb,bk⟩ := prepare G n conn (Clipping.positive cert) is test K allI hK
  obtain ⟨hp,edge⟩ := uniform_error G n conn cert is test ne pos B bj bq bu bb
  let c := initial es is test K i
  let N := limit es is K
  let p := probes V q J τ
  let z := rounded vs q (accuracy vs es τ)
  refine ⟨fun d => B.plans p N c (z d), fun d => B.output p N c (z d),?_,?_,?_,?_⟩
  · intro d d' k agree
    refine congrArg B.plan (B.causal p N c (z d) (z d') (k+1) ?_)
    intro j h hj
    exact congrArg (Grid.snap vs q (accuracy vs es τ)) (agree j h hj)
  · intro d
    have h := B.snapped_sound (J := J) (q := q) N c d (B.plans p N c (z d)) hp
      (show accuracy vs es τ ≤ τ from min_le_left _ _) edge (fun _ _ => rfl)
    rw [bj,bq,bu,bb,bk] at h
    exact h
  · exact ⟨B,bj,by rw [bu,bq],bu,bb,bk,fun _ => rfl⟩
  · intro P
    let f := fun d => decide (P (B.output p N c d))
    have dep : ∀ d d', (∀ j, j < N → d j = d' j) → f d = f d' := by
      intro d d' eq
      have o : B.output p N c d = B.output p N c d' := congrArg Engine.finish
        (B.causal p N c d d' 0 (fun j _ hj => eq j hj))
      simp [f,o]
    have m := Grid.tape_measurable vs q (accuracy vs es τ) N f dep
    simpa only [Set.preimage, Set.mem_singleton_iff, f, decide_eq_true_eq] using!
      m (measurableSet_singleton true)

variable [Fintype E]

/-- A concrete sampling law, an actual controller and a measurable error
    event. Only the scalar law, graph data, test comparison and the explicit
    spectral parameter restrictions are inputs. A timeout counts as failure. -/
theorem snapped (G : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst) (hu : ∀ e, 0 < u e)
    {t : ℝ} {F : Side ℝ vs} (cert : Clipping.Certificate vs es src dst u t F)
    (is : List I) (test : I → Side ℝ vs) (K : ℝ)
    (ne : is ≠ []) (allI : ∀ i, i ∈ is) (hK : 1 ≤ K)
    (cov : ∀ Z : Side ℝ vs, Covers vs (Start.cut vs es (Clipping.clip vs es t u) src dst Z)
      (fun i => Start.cut vs es (Clipping.clip vs es t u) src dst (test i)) K)
    {q J : ℕ} {τ : ℝ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (law : StandardCauchy ρ) (pos : 0 < τ) (a B : ℝ) (ha : 0 ≤ a) (hb : 0 < B)
    (margin : 2^J * B + 4^J * (4*τ) ≤ 3^J * a) :
    ∃ (i : I) (out : (ℕ → Draw V) → Option (Side ℝ vs)),
      (∀ j, value vs es (Clipping.clip vs es t u) src dst (test i) ≤
          value vs es (Clipping.clip vs es t u) src dst (test j)) ∧
      (∃ plans : (ℕ → Draw V) → ℕ → Plan G,
        (∀ d d' k, (∀ j, k < j → j < limit es is K → d j = d' j) → plans d k = plans d' k) ∧
        (∀ d, Program G (Clipping.clip vs es t u) is test K i (probes V q J τ) id
          (fun j => (plans d j,d j)) (out d))) ∧
      Produced G (Clipping.clip vs es t u) is test K i q J τ out ∧
      (tapeLaw (drawLaw V ρ)).real {d | ¬Success vs es src dst u F (out d)} ≤
        limit es is K * failureBudget vs.length (Fintype.card E) (probes V q J τ) a B := by
  obtain ⟨i,best,safe⟩ := safe_run G n conn hu cert is test K ne allI hK cov
  obtain ⟨plans,out,causal,run,produced,meas⟩ := compiled G n conn cert is test K ne allI hK i q J pos
  refine ⟨i,out,best,⟨plans,causal,run⟩,produced,?_⟩
  refine backward G (probes V q J τ) (sampling law V q J τ) a B ha hb margin _ plans
    causal _ (meas (fun o => ¬ Success vs es src dst u F o)) ?_
  intro d good failed
  exact failed (safe _ _ (replay (run d)) good)

end UniformCut.Tape
