/-
A time-limited trace of the numerical algorithm. An update records the
observed failure of the power test and actual medians of solved probes.
A local success event only has to imply visibility and two tail counts.
In particular, it does not assume a gap or the quality of an output cut.
-/
import Applications.Cut.Uniform.Analysis.Theory.Final
import Algorithms.Cut.Common.Theory.FiniteSum
import Applications.Cut.Uniform.Analysis.Theory.Sketch
import Applications.Cut.Uniform.Spectral.Theory.Eigen

noncomputable section
namespace UniformCut.Observed
open CutCertificate Sides Spectral RealCut
variable {V E I T J : Type} [DecidableEq V]

/-- A complete series of failed energy checks at centered approximate solves. -/
structure Miss (vs : List V) (es : List E) (src dst : E → V) (x : Walk V E ℝ) where
  g : ℕ → V → ℝ
  residual : ℕ → V → ℝ
  shift : ℕ → ℝ
  τ : ℝ
  steps : ℕ
  tol : 0 ≤ τ
  centered : ∀ i, i ≤ steps → total vs (g i) = 0
  raw : ∀ i, i < steps → ∀ u, system vs es src dst x.w (fun j => g (i+1) j + shift i) u =
      g i u + residual i u
  error : ∀ i, i < steps → dot vs (residual i) (residual i) ≤ τ*τ
  missed : ∀ i, i < steps → 0 < dot vs (g (i+1)) (g (i+1)) →
    ¬ form es src dst x.w (g (i+1)) (g (i+1)) ≤ dot vs (g (i+1)) (g (i+1))

variable {vs : List V} {es : List E} {src dst : E → V} {x : Walk V E ℝ}
  {lam load : E → ℝ}

/-- Choose the tested direction from the walk alone, before seeing the start. -/
def visible (G : Graph vs es src dst) (v : Valid vs es src dst (ell vs) lam load x)
    (d : Miss vs es src dst x) : Prop :=
  ∀ fail : ¬ Slow.Gap vs (Voltages.applyP vs x.P),
    let a := Classical.choose (slow_eigenvector G v.equation fail)
    2^d.steps * Real.sqrt (dot vs (d.g 0) (d.g 0)) + 4^d.steps * (4*d.τ) <
      3^d.steps * |dot vs (d.g 0) a|

theorem gap (G : Graph vs es src dst) (v : Valid vs es src dst (ell vs) lam load x)
    (d : Miss vs es src dst x) (h : visible G v d) :
    Slow.Gap vs (Voltages.applyP vs x.P) := by
  by_contra fail
  let a := Classical.choose (slow_eigenvector G v.equation fail)
  obtain ⟨b,_,unit,nn,sm,eig⟩ := Classical.choose_spec (slow_eigenvector G v.equation fail)
  let norm := fun i => Real.sqrt (dot vs (d.g i) (d.g i))
  have nr (i : ℕ) (_ : i ≤ d.steps) : 0 ≤ norm i ∧ dot vs (d.g i) (d.g i) = norm i * norm i :=
    ⟨Real.sqrt_nonneg _, (Real.mul_self_sqrt (square_nonneg vs (d.g i))).symm⟩
  rcases Spectral.test vs es src dst x.w G.ndV G.allV d.g d.residual d.shift norm d.τ d.steps
      d.tol nr d.centered d.raw d.error with hit | lost
  · obtain ⟨i,hi,_,pos,energy⟩ := hit
    exact d.missed i hi pos energy
  · have lost' := lost a b unit nn sm eig
    rw [mag_eq_abs] at lost'
    exact (not_lt_of_ge lost') (h fail)

/-- The measured medians may be selected by any tie-breaking rule. -/
structure Batch (vs : List V) (es : List E) (src dst : E → V) (x : Walk V E ℝ)
    (r : E → ℝ) where
  probes : List ℕ
  g : ℕ → V → ℝ
  y : ℕ → V → ℝ
  residual : ℕ → V → ℝ
  shift : ℕ → ℝ
  τ : ℝ
  tol : 0 ≤ τ
  precision : ∀ e, x.w e * τ ≤ x.c e
  raw : ∀ j i, system vs es src dst x.w (y j) i = g j i + residual j i
  error : ∀ j, dot vs (residual j) (residual j) ≤ τ*τ
  median : ∀ e, Sweep.Median probes
    (fun j => Sketch.sample src dst x.w x.c (fun i => y j i - shift j) e - r e)

variable {r : E → ℝ}

def tails (d : Batch vs es src dst x r) (l : E → ℝ) : Prop :=
  ∀ e, Sketch.Tails d.probes (l e)
    (fun j => Sketch.sample src dst x.w x.c (Voltages.applyP vs x.P (d.g j)) e)

theorem estimates (G : Graph vs es src dst) (v : Valid vs es src dst (ell vs) lam load x)
    (d : Batch vs es src dst x r) (h : tails d load) :
    (∀ e, load e ≤ 2*r e+2) ∧ (∀ e, r e ≤ 2*load e+1) := by
  have err := Sketch.samples vs es src dst x.w x.c x.P d.g d.y d.residual d.shift d.τ
    G.ndV G.allV (fun e => (v.ratePos e).le) v.capPos v.equation d.raw d.error d.tol d.precision
  have both := fun e => Sketch.median_bound d.probes (load e) (r e) _ _ (h e) (err e) (d.median e)
  exact ⟨fun e => (both e).1,fun e => (both e).2⟩

/-- Indices count down from the call limit. There is an explicit timeout
    outcome. The predicate ok may depend on the entire random tape. -/
inductive Trace (G : Graph vs es src dst) (js : List J) (q : J → E → ℝ)
    (u base : E → ℝ) (K : ℝ) (ok : ℕ → Prop) :
    (J → ℝ) → List T → Side ℝ vs → ℕ → Option (Side ℝ vs) → Prop where
  | done (w X k) : Trace G js q u base K ok w [] X k (some X)
  | timeout (w a ts X) : Trace G js q u base K ok w (a :: ts) X 0 none
  | sweep {w a ts X p lam load x Y k out} :
    Persistent.Call vs es src dst js q u base (factor vs) (ell vs) w X p lam load x →
    Persistent.SweepStep vs es src dst x (factor vs) Y →
    Trace G js q u base K ok w (a :: ts) Y k out →
    Trace G js q u base K ok w (a :: ts) X (k+1) out
  | update {w a ts X p lam load x} {r : E → ℝ} {k out}
    (call : Persistent.Call vs es src dst js q u base (factor vs) (ell vs) w X p lam load x)
    (d : Miss vs es src dst x) (b : Batch vs es src dst x r) :
    (ok k → visible G call.valid d ∧ tails b load) →
    Trace G js q u base K ok
      (Weights.step K w (Pricing.score es q (fun e => Pricing.sketch (r e)))) ts X k out →
    Trace G js q u base K ok w (a :: ts) X (k+1) out

variable {G : Graph vs es src dst} {js : List J} {q : J → E → ℝ} {u base : E → ℝ}
  {K : ℝ} {ok : ℕ → Prop} {w : J → ℝ} {ts : List T} {X : Side ℝ vs}
  {N : ℕ} {out : Option (Side ℝ vs)}

/-- Each paid call either consumes an update label or halves the expansion.
    On the good events this exhausts the labels before a timeout. -/
theorem complete (tr : Trace G js q u base K ok w ts X N out)
    (n : 2 ≤ vs.length) (conn : Network.Connected es src dst) (hu : ∀ e, 0 < u e)
    (events : ∀ i, i < N → ok i)
    (f : ℕ) (enough : ts.length + f ≤ N + 1)
    (room : ∀ Y, value vs es u src dst X < 2^f * value vs es u src dst Y) :
    ∃ m Z, out = some Z ∧ Persistent.Run vs es src dst js q u base (factor vs) (ell vs) K
      w ts X m Z := by
  induction tr generalizing f with
  | done => exact ⟨_,_,rfl,.done _ _⟩
  | timeout w a ts X =>
    rw [List.length_cons] at enough
    have z : f = 0 := by omega
    have := room X
    simp [z] at this
  | @sweep w a ts X p l y x Y k o call sweep _ ih =>
    cases f with
    | zero => simpa using room X
    | succ f =>
      have gain := Persistent.reduction G conn hu (bounds vs n).1.apos call sweep
      have room' (S) : value vs es u src dst Y < 2^f * value vs es u src dst S := by
        have hh := room S
        rw [pow_succ] at hh
        linarith
      obtain ⟨m,Z,eq,run⟩ := ih (fun i hi => events i (by omega)) f (by omega) room'
      exact ⟨m+1,Z,eq,.sweep call sweep run⟩
  | @update w a ts X p l y x r k o call d b safe _ ih =>
    obtain ⟨vis,t⟩ := safe (events k (by omega))
    obtain ⟨low,high⟩ := estimates G call.valid b t
    rw [List.length_cons] at enough
    obtain ⟨m,Z,eq,run⟩ := ih (fun i hi => events i (by omega)) f (by omega) room
    exact ⟨m,Z,eq,.update (r := r) call (gap G call.valid d vis) low high run⟩

def limit (es : List E) (is : List I) (K : ℝ) : ℕ :=
  rounds (tests es is) K + fuel K - 1

variable [DecidableEq E]

def Execution (G : Graph vs es src dst) (u : E → ℝ)
    (is : List I) (test : I → Side ℝ vs) (K : ℝ) (i : I)
    (ok : ℕ → Prop) (out : Option (Side ℝ vs)) : Prop :=
  Trace G (tests es is) (Persistent.tests vs es src dst u test) u (uniform es) K ok
    (fun _ => 1) (List.finRange (rounds (tests es is) K)) (test i) (limit es is K) out

def Success (vs : List V) (es : List E) (src dst : E → V) (u : E → ℝ)
    (F : Side ℝ vs) (out : Option (Side ℝ vs)) : Prop :=
  ∃ Z, out = some Z ∧ Accurate vs es src dst u (Clipping.choose vs es src dst u Z F)

/-- A timed trace may start from any minimizing test. -/
theorem safe_run_of_best (G : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst) (hu : ∀ e, 0 < u e)
    {t : ℝ} {F : Side ℝ vs} (cert : Clipping.Certificate vs es src dst u t F)
    (is : List I) (test : I → Side ℝ vs) (K : ℝ)
    (i : I) (best : ∀ j, value vs es (Clipping.clip vs es t u) src dst (test i) ≤
      value vs es (Clipping.clip vs es t u) src dst (test j))
    (allI : ∀ i, i ∈ is) (hK : 1 ≤ K)
    (cov : ∀ S : Side ℝ vs, Covers vs (Start.cut vs es (Clipping.clip vs es t u) src dst S)
      (fun i => Start.cut vs es (Clipping.clip vs es t u) src dst (test i)) K) :
    ∀ (ok : ℕ → Prop) out,
        Execution G (Clipping.clip vs es t u) is test K i ok out →
        (∀ a, a < limit es is K → ok a) → Success vs es src dst u F out := by
  have all := (single_game_of_best vs es src dst _ is test K G n conn
    (Clipping.positive cert) hK i best allI cov).2
  intro good o run events
  have cp := Clipping.positive cert
  have start := fun Y => Start.comparison G conn cp test K _ hK
    (value_pos G conn cp (test i)).le best Y (cov Y)
  have bd : K < (2:ℝ) ^ fuel K :=
    Nat.find_spec (pow_unbounded_of_one_lt K (show (1:ℝ) < 2 by norm_num))
  unfold Execution at run
  obtain ⟨m,Z,eq,run'⟩ := complete run n conn cp events (fuel K)
    (by rw [List.length_finRange]; unfold limit; omega)
    (fun Y => (start Y).trans_lt (mul_lt_mul_of_pos_right bd (value_pos G conn cp Y)))
  exact ⟨Z,eq,original G n conn hu cert Z (all m Z run').2.2⟩

/-- A fully quantified call limit and an output bound on the original input.
    Sweeps can choose any qualifying threshold, and errors in the linear
    solves can depend arbitrarily on observations made so far. -/
theorem safe_run (G : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst) (hu : ∀ e, 0 < u e)
    {t : ℝ} {F : Side ℝ vs} (cert : Clipping.Certificate vs es src dst u t F)
    (is : List I) (test : I → Side ℝ vs) (K : ℝ)
    (ne : is ≠ []) (allI : ∀ i, i ∈ is) (hK : 1 ≤ K)
    (cov : ∀ S : Side ℝ vs, Covers vs (Start.cut vs es (Clipping.clip vs es t u) src dst S)
      (fun i => Start.cut vs es (Clipping.clip vs es t u) src dst (test i)) K) :
    ∃ i, (∀ j, value vs es (Clipping.clip vs es t u) src dst (test i) ≤
        value vs es (Clipping.clip vs es t u) src dst (test j)) ∧
      ∀ (ok : ℕ → Prop) out,
        Execution G (Clipping.clip vs es t u) is test K i ok out →
        (∀ a, a < limit es is K → ok a) → Success vs es src dst u F out := by
  obtain ⟨i,best,_⟩ := Start.initial G conn (Clipping.positive cert) is test K ne allI hK cov
  exact ⟨i,best,safe_run_of_best G n conn hu cert is test K i best allI hK cov⟩

end UniformCut.Observed
