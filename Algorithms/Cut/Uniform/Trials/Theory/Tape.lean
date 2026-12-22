/-
A reference interpreter for the numerical trace. The state at a call fixes
a walk before the next draw. Exact solves provide legal residuals for every
tape, even tapes on which every probe misses. The construction is classical.
-/
import Algorithms.Cut.Uniform.Experiment.Theory.Sampled
import Algorithms.Cut.Uniform.Sweep.Theory.Scan
import Algorithms.Cut.Uniform.Complexity.Theory.Model

noncomputable section
namespace UniformCut.Tape
open Sides CutCertificate RealCut Observed Spectral Voltages

variable {V E T I J D : Type} [DecidableEq V]
  {vs : List V} {es : List E} {src dst : E → V} {G : Graph vs es src dst}

def mean (vs : List V) (z : V → ℝ) : ℝ :=
  total vs z / total vs (fun _ => (1 : ℝ))

def power (s : Plan G) (z : V → ℝ) : ℕ → V → ℝ
  | 0 => fun i => z i - mean vs z
  | k+1 => applyP vs s.x.P (power s z k)

theorem solve (s : Plan G) (z : V → ℝ) :
    system vs es src dst s.x.w (applyP vs s.x.P z) = z := by
  funext i
  exact (Network.solves vs es src dst _ _ G.ndV G.allV s.valid.equation z i).symm

theorem centered (n : 2 ≤ vs.length) (s : Plan G) (z : V → ℝ) (k : ℕ) :
    total vs (power s z k) = 0 := by
  induction k with
  | zero =>
    rw [power, CutEntropy.total_sub vs z (fun _ => mean vs z), total_const]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (bounds vs n).1.vertices.ne').symm
  | succ k ih =>
    rw [power, ← Spectral.mass vs es src dst s.x.w G.ndV G.allV, solve, ih]

/-- We test the iterate immediately after each solve. -/
def Hit (s : Plan G) (p : Experiment D V) (d : D) (i : ℕ) : Prop :=
  let f := power s (p.start d) (i+1)
  0 < dot vs f f ∧ form es src dst s.x.w f f ≤ dot vs f f

def Found (s : Plan G) (p : Experiment D V) (d : D) : Prop :=
  ∃ i, i < p.steps ∧ Hit s p d i

/-- If the test succeeds, an actual grid value for the *first* qualifying
    iterate witnesses a sweep accepted by the price game. -/
theorem first_sweep (n : 2 ≤ vs.length) (s : Plan G) (p : Experiment D V) (d : D)
    (ok : Found s p d) :
    ∃ (i : ℕ) (Y : Side ℝ vs), i < p.steps ∧ Hit s p d i ∧
      (∀ j, j < i → ¬Hit s p d j) ∧ Persistent.SweepStep vs es src dst s.x (factor vs) Y ∧
      ∃ (m : ℝ) (b : Bool) (r : ℝ),
        let t := fun j => power s (p.start d) (i+1) j - m
        Sweep.Median vs t ∧ r ∈ (0 :: vs.map (fun j => Sweep.part b (t j))) ∧
        Y.val = selected vs b t r := by
  classical
  unfold Found at ok
  let i := Nat.find ok
  have hi : i < p.steps ∧ Hit s p d i := Nat.find_spec ok
  have least : ∀ j, j < i → ¬Hit s p d j := by
    intro j less hit
    exact (Nat.find_min ok less) ⟨less.trans hi.1,hit⟩
  let f := power s (p.start d) (i+1)
  have cf := centered n s (p.start d) (i+1)
  obtain ⟨nz,lo⟩ := hi.2
  obtain ⟨m,med⟩ := Sweep.median vs f
  have par := (bounds vs n).1
  have v := s.valid
  obtain ⟨b,r,hr,good⟩ := Slow.cheap_at vs es src dst s.x.c s.x.w s.lam s.x.h f
    s.x.alpha s.x.beta (factor vs) (ell vs) m G.allV (fun e => (v.capPos e).le)
    v.incidence v.ratePos v.occupation v.rate v.dominates par.apos par.ellpos.le par.factor
    cf nz med lo
  obtain ⟨r',grid,hr',eq⟩ := Sweep.finite_grid vs (fun j => f j - m) G.allV b r hr
  rw [←eq] at good
  obtain ⟨Y,sel,_⟩ := good_side G b (fun j => f j-m) r' good
  exact ⟨i,Y,hi.1,hi.2,least,⟨f,m,b,r',cf,nz,lo,med,hr',sel,good⟩,m,b,r',med,grid,sel⟩

omit [DecidableEq V] in
private theorem zero_error : dot vs (fun _ => (0:ℝ)) (fun _ => 0) ≤ 0*0 := by
  unfold dot
  rw [total_zero vs _ (by simp)]
  norm_num

def miss (n : 2 ≤ vs.length) (s : Plan G) (p : Experiment D V) (d : D)
    (no : ¬Found s p d) : Miss vs es src dst s.x where
  g := power s (p.start d)
  residual := fun _ _ => 0
  shift := fun _ => 0
  τ := 0
  steps := p.steps
  tol := le_rfl
  centered := fun i _ => centered n s _ i
  raw := by
    intro i _ u
    simp only [power, add_zero, solve]
  error := fun _ _ => zero_error
  missed := fun i lt h t => no ⟨i,lt,h,t⟩

def sample (s : Plan G) (p : Experiment D V) (d : D) (e : E) (j : ℕ) : ℝ :=
  Sketch.sample src dst s.x.w s.x.c (applyP vs s.x.P (p.probes j d)) e

def estimate (s : Plan G) (p : Experiment D V) (d : D) (e : E) :=
  Sweep.middle (Sweep.sorted (p.js.map (sample s p d e)))

def batch (s : Plan G) (p : Experiment D V) (d : D) :
    Batch vs es src dst s.x (estimate s p d) where
  probes := p.js
  g := fun j => p.probes j d
  y := fun j => applyP vs s.x.P (p.probes j d)
  residual := fun _ _ => 0
  shift := fun _ => 0
  τ := 0
  tol := le_rfl
  precision := fun e => by rw [mul_zero]; exact (s.valid.capPos e).le
  raw := fun j i => by rw [solve,add_zero]
  error := fun _ => zero_error
  median := fun e => by
    simp only [sub_zero]
    exact Sweep.middle_ok p.js (sample s p d e)

/-- An update made on input z must certify the missed test and all probes
    against the original draw d. This covers exact and rounded tapes. -/
def MissEvidence (s : Plan G) (p : Experiment D V) (d z : D) : Prop :=
  ∃ (m : Miss vs es src dst s.x) (b : Batch vs es src dst s.x (estimate s p z))
    (shift : ℝ), m.g 0 = (fun i => p.start d i - shift) ∧ m.steps = p.steps ∧
    m.τ ≤ p.τ ∧ b.probes = p.js ∧ b.g = (fun j => p.probes j d)

/-- The only mutable data are the weights, the incumbent and the queue
    of unused fast labels. The positivity invariant is carried as a proof. -/
structure State (vs : List V) (J T : Type) where
  w : J → ℝ
  positive : ∀ j, 0 < w j
  X : Side ℝ vs
  labels : List T

/-- Data shared by all states. The choice of walk is a function of the
    live state alone. No draw or future continuation is available here. -/
structure Engine (G : Graph vs es src dst) (J T : Type) where
  js : List J
  q : J → E → ℝ
  u : E → ℝ
  base : E → ℝ
  K : ℝ
  lower : 1 ≤ K
  n : 2 ≤ vs.length
  nonneg : ∀ j e, 0 ≤ q j e
  plan : State vs J T → Plan G
  ready : ∀ c, ∃ prices, Persistent.Call vs es src dst js q u base (factor vs) (ell vs)
      c.w c.X prices (plan c).lam (plan c).load (plan c).x

/-- The index of the first successful test, including ties in the inequality. -/
def hitIndex {s : Plan G} {p : Experiment D V} {d : D} (ok : Found s p d) : Fin p.steps := by
  classical
  unfold Found at ok
  exact ⟨Nat.find ok,(Nat.find_spec ok).1⟩

theorem hitIndex_spec {s : Plan G} {p : Experiment D V} {d : D} (ok : Found s p d) :
    Hit s p d (hitIndex ok).val ∧ ∀ j, j < (hitIndex ok).val → ¬ Hit s p d j := by
  classical
  unfold Found at ok
  have h := Nat.find_spec ok
  exact ⟨h.2,fun j lt earlier => Nat.find_min ok lt ⟨lt.trans h.1,earlier⟩⟩

/-- The fallback depth is used only by the extension to arbitrary multigraphs. -/
def sortDepth (n m : ℕ) := if m ≤ n^2 then Work.depth n else Work.bits (n + 2*m + 1)

theorem sortDepth_spec (n m : ℕ) : n + 2*m + 1 ≤ 2^sortDepth n m := by
  unfold sortDepth
  split
  · exact Work.sweep_room (by assumption)
  · exact (Work.width _).le

theorem choose_valid (n : 2 ≤ vs.length) (s : Plan G) (p : Experiment D V) (d : D)
    (ok : Found s p d) :
    let f := power s (p.start d) ((hitIndex ok).val + 1)
    let out := SweepScan.choose vs es src dst s.x.c (factor vs) f (sortDepth vs.length es.length)
    ∃ Y : Side ℝ vs, Y.val = out.1 ∧ Persistent.SweepStep vs es src dst s.x (factor vs) Y := by
  have h := (hitIndex_spec ok).1
  exact (SweepScan.choose_step G n s.valid (centered n s _ _) h.1 h.2 _
    (sortDepth_spec vs.length es.length)).1

/-- The vertex list is determined by the sorted scan. Choice only packages
    this specific list with its proof of nontriviality. -/
def swept (n : 2 ≤ vs.length) (s : Plan G) (p : Experiment D V) (d : D)
    (ok : Found s p d) : Side ℝ vs :=
  Classical.choose (choose_valid n s p d ok)

theorem swept_valid (n : 2 ≤ vs.length) (s : Plan G) (p : Experiment D V) (d : D)
    (ok : Found s p d) :
    Persistent.SweepStep vs es src dst s.x (factor vs) (swept n s p d ok) :=
  (Classical.choose_spec (choose_valid n s p d ok)).2

theorem swept_eq (n : 2 ≤ vs.length) (s : Plan G) (p : Experiment D V) (d : D)
    (ok : Found s p d) (density : es.length ≤ vs.length^2) :
    (swept n s p d ok).val =
      (SweepScan.choose vs es src dst s.x.c (factor vs)
        (power s (p.start d) ((hitIndex ok).val + 1)) (Work.depth vs.length)).1 := by
  rw [← show sortDepth vs.length es.length = Work.depth vs.length from ite_eq_left density]
  exact (Classical.choose_spec (choose_valid n s p d ok)).1

namespace Engine
variable (B : Engine G J T) (p : Experiment D V)

def update (c : State vs J T) (d : D) (rest : List T) : State vs J T :=
  let r := estimate (B.plan c) p d
  ⟨Weights.step B.K c.w (Pricing.score es B.q (fun e => Pricing.sketch (r e))),
    Adaptive.positive_update es B.q r B.K c.w B.lower c.positive B.nonneg,c.X,rest⟩

def turn (c : State vs J T) (d : D) : State vs J T := by
  classical
  exact match c.labels with
    | [] => c
    | _ :: rest =>
      if ok : Found (B.plan c) p d then { c with X := swept B.n (B.plan c) p d ok }
      else B.update p c d rest

theorem turn_hit {c : State vs J T} {d : D} {a : T} {rest : List T}
    (queue : c.labels = a :: rest) (hit : Found (B.plan c) p d) :
    B.turn p c d = {c with X := swept B.n (B.plan c) p d hit} := by
  simp [turn, queue, hit]

theorem turn_miss {c : State vs J T} {d : D} {a : T} {rest : List T}
    (queue : c.labels = a :: rest) (no : ¬Found (B.plan c) p d) :
    B.turn p c d = B.update p c d rest := by
  simp [turn, queue, no]

/-- Index i refers to i calls left. The transition from i+1 to i uses
    just draw d i. The value at the initial counter N is always c. -/
def stage : ℕ → State vs J T → (ℕ → D) → ℕ → State vs J T
  | 0, c, _, _ => c
  | k+1, c, d, i => if k < i then c else stage k (B.turn p c (d k)) d i

theorem start (N : ℕ) (c : State vs J T) (d : ℕ → D) : B.stage p N c d N = c := by
  cases N <;> simp [stage]

theorem idle (N : ℕ) (c : State vs J T) (d : ℕ → D) (nil : c.labels = []) (i : ℕ) :
    B.stage p N c d i = c := by
  induction N with
  | zero => rfl
  | succ k ih =>
    have step : B.turn p c (d k) = c := by simp [turn,nil]
    rw [stage, step, ih, ite_self]

/-- Pathwise nonanticipation, including for inputs outside the support of
    any distribution. This is a deterministic property, before measurability. -/
theorem causal (N : ℕ) (c : State vs J T) (d d' : ℕ → D) (i : ℕ)
    (same : ∀ j, i ≤ j → j < N → d j = d' j) :
    B.stage p N c d i = B.stage p N c d' i := by
  induction N generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [stage, stage]
    split
    · rfl
    · rename_i h
      rw [same k (by omega) (by omega)]
      exact ih _ fun j a b => same j a (by omega)

def finish (c : State vs J T) : Option (Side ℝ vs) :=
  match c.labels with
  | [] => some c.X
  | _ :: _ => none

def output (N : ℕ) (c : State vs J T) (d : ℕ → D) := finish (B.stage p N c d 0)
def plans (N : ℕ) (c : State vs J T) (d : ℕ → D) (i : ℕ) := B.plan (B.stage p N c d (i+1))

/-- The transition uses z for its decision and records a replay on d. -/
theorem transition (c : State vs J T) (k : ℕ) (d z : ℕ → D) (l : ℕ → Plan G)
    (out : Option (Side ℝ vs))
    (cert : ¬Found (B.plan c) p (z k) → MissEvidence (B.plan c) p (d k) (z k))
    (ready : l k = B.plan c)
    (run : let next := B.turn p c (z k)
           Replay G B.js B.q B.u B.base B.K p (fun j => (l j,d j))
             next.w next.labels next.X k out)
    (active : c.labels ≠ []) :
    Replay G B.js B.q B.u B.base B.K p (fun j => (l j,d j)) c.w c.labels c.X (k+1) out := by
  obtain ⟨prices,call⟩ := B.ready c
  cases queue : c.labels with
  | nil => exact False.elim (active queue)
  | cons a rest =>
    by_cases hit : Found (B.plan c) p (z k)
    · simp only [B.turn_hit p queue hit, queue] at run
      exact .sweep call (swept_valid B.n (B.plan c) p (z k) hit) run
    · rw [B.turn_miss p queue hit] at run
      have call' : Persistent.Call vs es src dst B.js B.q B.u B.base (factor vs) (ell vs)
          c.w c.X prices (l k).lam (l k).load (l k).x := by rw [ready]; exact call
      have evidence := cert hit
      rw [← ready] at evidence
      obtain ⟨m,b,shift,init,steps,error,js,g⟩ := evidence
      refine .update (r := estimate (l k) p (z k)) call' m b shift init steps error js g ?_
      rw [ready]
      exact run

/-- Replay a policy on its original draws, given local residual certificates. -/
theorem sound (N : ℕ) (c : State vs J T) (d z : ℕ → D) (l : ℕ → Plan G)
    (cert : ∀ c k, ¬Found (B.plan c) p (z k) → MissEvidence (B.plan c) p (d k) (z k))
    (agree : ∀ i, i < N → l i = B.plans p N c z i) :
    Replay G B.js B.q B.u B.base B.K p (fun j => (l j,d j)) c.w c.labels c.X N
      (B.output p N c z) := by
  induction N generalizing c with
  | zero =>
    simp only [output, stage, finish]
    cases c.labels with
    | nil => exact .done _ _ _
    | cons => exact .timeout _ _ _ _
  | succ k ih =>
    by_cases nil : c.labels = []
    · rw [output, B.idle p _ _ _ nil, finish, nil]
      exact .done _ _ _
    · have current : l k = B.plan c := by rw [agree k (by omega), plans, start]
      refine B.transition p c k d z l _ (cert c k) current ?_ nil
      have rest : ∀ i, i < k → l i = B.plans p k (B.turn p c (z k)) z i := by
        intro i h
        rw [agree i (by omega), plans, stage, ite_eq_right (by omega)]
        rfl
      rw [output, stage, ite_eq_right (by omega)]
      exact ih _ rest

theorem runs (N : ℕ) (c : State vs J T) (d : ℕ → D) (tol : 0 ≤ p.τ) :
    Replay G B.js B.q B.u B.base B.K p (fun j => (B.plans p N c d j,d j))
      c.w c.labels c.X N (B.output p N c d) :=
  B.sound p N c d d _ (fun c k no =>
    ⟨miss B.n (B.plan c) p (d k) no, batch (B.plan c) p (d k),
      mean vs (p.start (d k)), rfl, rfl, tol, rfl, rfl⟩) (fun _ _ => rfl)

end Engine

variable [DecidableEq E] {u : E → ℝ}

abbrev Labels (es : List E) (is : List I) (K : ℝ) :=
  Fin (rounds (tests es is) K)

/-- Produce a call generator for all positive weights by the rate and
    resolvent construction, with no cut-family quality assumption. -/
theorem prepare (G : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst) (hu : ∀ e, 0 < u e)
    (is : List I) (test : I → Side ℝ vs) (K : ℝ)
    (allI : ∀ i, i ∈ is) (hK : 1 ≤ K) :
    ∃ B : Engine G (E ⊕ I) (Labels es is K),
      B.js = tests es is ∧ B.q = Persistent.tests vs es src dst u test ∧
      B.u = u ∧ B.base = uniform es ∧ B.K = K := by
  let q := Persistent.tests vs es src dst u test
  have law := fun i => Current.concrete_law es (Start.cut vs es u src dst (test i))
    u src dst (fun e => (hu e).le) (Start.normal G conn hu (test i))
  have qp : ∀ j e, 0 ≤ q j e := by
    intro j e
    cases j with
    | inl a => simp only [q, Persistent.tests, Game.tests]; split <;> norm_num
    | inr i => exact (law i).nonneg e
  have qu : ∀ j, total es (q j) = 1 := by
    intro j
    cases j with
    | inl a =>
      have h := Game.point es (fun _ => (1:ℝ)) a G.ndE
      simpa only [q, Persistent.tests, Game.tests, mul_one, ite_eq_left (G.allE a)] using h
    | inr i => exact (law i).unit
  have nonempty : vs ≠ [] := List.length_pos_iff.mp (by omega)
  obtain ⟨a,_⟩ := List.exists_mem_of_ne_nil vs nonempty
  obtain ⟨e,he,_⟩ := incident G conn n a
  have sch := schedule vs es is K (List.ne_nil_of_mem he) G.allE allI hK
  have get (c : State vs (E ⊕ I) (Labels es is K)) :
      ∃ s : Plan G, ∃ p, Persistent.Call vs es src dst (tests es is) q u (uniform es)
        (factor vs) (ell vs) c.w c.X p s.lam s.load s.x := by
    obtain ⟨p,l,r,x,h⟩ := Persistent.next_call G (bounds vs n).1 conn (incident G conn n)
      (iters vs) sch.iters hu sch.nonempty sch.bp sch.bu qp qu c.positive c.X
    exact ⟨⟨x,l,r,h.valid⟩,p,h⟩
  exact ⟨⟨_,_,u,uniform es,K,hK,n,qp,fun c => (get c).choose,
    fun c => (get c).choose_spec⟩,rfl,rfl,rfl,rfl,rfl⟩

def initial (es : List E) (is : List I) (test : I → Side ℝ vs) (K : ℝ) (i : I) :
    State vs (E ⊕ I) (Labels es is K) :=
  ⟨fun _ => 1,fun _ => zero_lt_one,test i,List.finRange (rounds (tests es is) K)⟩

/-- A single deterministic controller works on every tape. At index k the
    plan cannot depend on draw k or any future draws. Indices count down. -/
theorem program_exists (G : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst) (hu : ∀ e, 0 < u e)
    (is : List I) (test : I → Side ℝ vs) (K : ℝ)
    (allI : ∀ i, i ∈ is) (hK : 1 ≤ K) (i : I) (p : Experiment D V) (tol : 0 ≤ p.τ) :
    ∃ (plans : (ℕ → D) → ℕ → Plan G) (out : (ℕ → D) → Option (Side ℝ vs)),
      (∀ d d' k, (∀ j, k < j → j < limit es is K → d j = d' j) → plans d k = plans d' k) ∧
      (∀ d d', (∀ j, j < limit es is K → d j = d' j) → out d = out d') ∧
      ∀ d, Program G u is test K i p id (fun j => (plans d j,d j)) (out d) := by
  obtain ⟨B,js,q,u',base,k⟩ := prepare G n conn hu is test K allI hK
  let c := initial es is test K i
  let N := limit es is K
  refine ⟨B.plans p N c,B.output p N c,?_,?_,?_⟩
  · intro d d' a agree
    exact congrArg B.plan (B.causal p N c d d' (a+1) agree)
  · intro d d' agree
    exact congrArg Engine.finish (B.causal p N c d d' 0 (fun j _ hj => agree j hj))
  · intro d
    have h := B.runs p N c d tol
    rw [js,q,u',base,k] at h
    exact h

end UniformCut.Tape
