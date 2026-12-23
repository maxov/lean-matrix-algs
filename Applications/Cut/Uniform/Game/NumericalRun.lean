import Applications.Cut.Uniform.Game.Numerical
import Applications.Cut.Uniform.Trials.Theory.ProbeLaw

/-! Play the numerical game with a fresh batch at each turn. Earlier
outcomes determine the prices and the laws of all subsequent systems. -/
noncomputable section
namespace UniformCut.RAM.Numerical
open MatrixAlgorithms GraphAlgorithms.Elim RealCut CutCertificate Sides Observed
open Work PricedState
variable {n m k d c : ℕ} {I L T : Type} [DecidableEq I] (b : Board n m I L)
local notation "vs" => List.finRange n
local notation "es" => List.finRange m

def Ready (T : Type) := ∀ s : State n m I T, ∀ e, 0 ≤ weights b.G b.is b.ls b.owner b.t s e
abbrev Input (n m k : ℕ) := RateLoop.Supply n m k × Draw (Fin n)

variable (nn : Ready b T) (B : Incidence.Sampler) (p w : ℕ)

def draw (k : ℕ) (s : State n m I T) : SC.DrawLaw (Input n m k) :=
  let A := PricedState.system b.G b.is b.ls b.owner b.t s (nn s)
  let α := degree b.G b.is b.ls b.owner b.t s
  (RateLoop.trial A b.edges α B p 13 w k).pair (fun _ => Grid.Coordinates.probes n m p)

def resolve (A : GraphAlgorithms.Graph n m) (p w : ℕ) (u : Adaptive.Tickets n m k)
    (rhs : Vec n) :=
  (runChecked A 1 (fun _ => one_pos) (logCopies_pos n k) rhs (Conditioning.solverBits p 13)
    u (Conditioning.absolute p) w (checkedLimit n m k (Conditioning.solverBits p 13))).getD 0

def step (s : State n m I T) (u : Input n m k) : State n m I T :=
  let A := PricedState.system b.G b.is b.ls b.owner b.t s (nn s)
  let α := degree b.G b.is b.ls b.owner b.t s
  let W := RateLoop.walkGraph A α p 13 w u.1.1
  decideTurn b s W.weight (scaled b.G b.t s) (resolve W p w u.1.2) p u.2

def output (N : ℕ) (s : State n m I T) (u : Fin N → Input n m k) :=
  Tape.Engine.finish (SC.play (step b nn p w) N s u)

theorem replay (N : ℕ) (s : State n m I T) (u : Fin N → Input n m k)
    (ok : SC.During (step b nn p w) (fun x y => Progress b x (step b nn p w x y)) N s u) :
    Runs b s N (output b nn p w N s u) := by
  induction N generalizing s with
  | zero =>
    unfold Runs output
    rw [SC.play,Tape.Engine.finish]
    cases s.labels
    · exact .done _ _ _
    · exact .timeout _ _ _ _
  | succ N ih => exact ok.1 N _ (ih _ _ ok.2)

def Wide (n m k p w : ℕ) :=
  Cslib.WordRAM.logWidth 12 (Incidence.Machine.scale n m (logCopies n k)
    (Conditioning.solverBits p 13)) ≤ w

/-- A successful turn gives both the transition and the hypotheses
needed to execute the walk on the same finite input. -/
def Successful (s : State n m I T) (u : Input n m k) :=
  let A := PricedState.system b.G b.is b.ls b.owner b.t s (nn s)
  let α := degree b.G b.is b.ls b.owner b.t s
  let W := RateLoop.walkGraph A α p 13 w u.1.1
  Progress b s (step b nn p w s u) ∧
  RateLoop.Sound A α p 13 w u.1.1 ∧ WalkCall.Reusable W p 13 k u.1.2 ∧
  Bounded b W.weight (resolve W p w u.1.2) p u.2 ∧
  LegalSweep b W.weight (scaled b.G b.t s) (resolve W p w u.1.2) p u.2

theorem success_risk (d c : ℕ) (hk : 0 < k) (wide : Wide n m k (precision n d c) w)
    (s : State n m I T) :
    let r := precision n d c
    (draw b nn B r w k s).mean (fun u => SC.miss (Successful b nn r w s u)) ≤
      (RateLoop.rounds n + 1 : ℝ) * (4/(k:ℝ)) + 5*share r := by
  intro r
  obtain ⟨_,risk⟩ := turn b.G b.edges b.is b.test b.ls b.owner b.t s b.hn b.conn b.cert
    b.layout B 13 w (precision_ge n d c) hk wide
  dsimp only [draw,SC.DrawLaw.pair]
  refine SC.DrawLaw.risk_then _ _ risk (mul_nonneg (by norm_num) (share_pos r).le) ?_
  intro u good
  obtain ⟨sound,a,ac,aw,_,_,al,call,box,reuse,branches⟩ := good
  rw [← al] at call box
  refine le_trans ?_ (Grid.Coordinates.probes_risk (graph b.G b.edges) b.hn b.cert d c a)
  apply SC.DrawLaw.mono
  intro z
  by_cases ok : Grid.Safe a (precision n d c) z
  · obtain ⟨progress,bounded,legal⟩ := transition b s r (precision_ge n d c) a _ _ call box branches z ok
    let A := PricedState.system b.G b.is b.ls b.owner b.t s (nn s)
    let α := degree b.G b.is b.ls b.owner b.t s
    have eq : WalkCall.network (edges := b.edges) a = RateLoop.walkGraph A α r 13 w u.1 := by
      simp only [WalkCall.network,RateLoop.walkGraph,GraphAlgorithms.Graph.mk.injEq]
      exact ⟨rfl,rfl,aw⟩
    change Progress b s (decideTurn b s a.x.w a.x.c
      (resolve (WalkCall.network (edges := b.edges) a) r w u.2) r z) at progress
    rw [ac,eq,aw] at progress
    change Bounded b a.x.w (resolve (WalkCall.network (edges := b.edges) a) r w u.2) r z at bounded
    rw [eq,aw] at bounded
    change LegalSweep b a.x.w a.x.c (resolve (WalkCall.network (edges := b.edges) a) r w u.2) r z at legal
    rw [ac,eq,aw] at legal
    have h : Progress b s (step b nn r w s (u,z)) := progress
    have all : Successful b nn r w s (u,z) :=
      ⟨h,sound,reuse,bounded,legal⟩
    simp [SC.miss,all,ok]
  simp only [SC.miss,ite_eq_right ok]
  split <;> simp

theorem local_risk (d c : ℕ) (hk : 0 < k) (wide : Wide n m k (precision n d c) w)
    (s : State n m I T) :
    let r := precision n d c
    (draw b nn B r w k s).mean (fun u => SC.miss (Progress b s (step b nn r w s u))) ≤
      (RateLoop.rounds n + 1 : ℝ) * (4/(k:ℝ)) + 5*share r := by
  intro r
  apply le_trans _ (success_risk b nn B w d c hk wide s)
  exact SC.DrawLaw.miss_mono _ (fun _ h => h.1)

end UniformCut.RAM.Numerical
