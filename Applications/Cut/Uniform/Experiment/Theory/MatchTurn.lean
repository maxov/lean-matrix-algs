/-
  The counted operations and the reference interpreter use identical
  tie-breaking. Replaying the measured frames reproduces the controller's
  state, including all weights and the remaining update labels.
-/
import Applications.Cut.Uniform.Trials.Theory.Snapped
import Applications.Cut.Uniform.Game.Theory.Metered

noncomputable section
namespace UniformCut.MatchTurn
open Sides CutCertificate RealCut Observed SparseTests Work

variable {V E T I L : Type} {vs : List V} {es : List E} {src dst : E → V}
  {is : List I} {ls : List L} {owner : L → V → Option I} {test : I → Side ℝ vs}
  {d c : ℕ} {K τ : ℝ}

private theorem middle_eq (xs : List ℕ) (f : ℕ → ℝ) (depth : ℕ)
    (enough : xs.length ≤ 2^depth) :
    (SweepScan.medianMeter xs f depth).1 = Sweep.middle (Sweep.sorted (xs.map f)) := by
  have h := SweepScan.sortMeter_spec (fun a b : ℝ => decide (a ≤ b)) depth (xs.map f)
    (by simpa using enough)
  exact congrArg Sweep.middle h.1

/-- The law of the draw is irrelevant to this pathwise comparison. -/
def experiment (V : Type) (n d c : ℕ) (τ : ℝ) :=
  probes V (72 * precision n d c) (6 * precision n d c) τ

abbrev State (vs : List V) (E I T : Type) := Tape.State vs (E ⊕ I) T

/-- State without subtype and positivity proofs, in the same order that
    the sparse operations update the data. -/
structure Raw (V E I T : Type) where
  w : E ⊕ I → ℝ
  labels : List T
  cut : List V

def forget (s : State vs E I T) : Raw V E I T := ⟨s.w,s.labels,s.X.val⟩

def move (s : Raw V E I T) (answer : Metered.Result V E I) : Raw V E I T :=
  match answer.next with
  | .inl Y => { s with cut := Y }
  | .inr (_,w) => { s with w, labels := s.labels.tail }

def output (s : Raw V E I T) : Option (List V) :=
  match s.labels with
  | [] => some s.cut
  | _ :: _ => none

theorem finish (s : State vs E I T) :
    output (forget s) = (Tape.Engine.finish s).map Subtype.val := by
  cases h : s.labels <;> simp [Tape.Engine.finish,output,forget,h]

variable [DecidableEq V] {G : Graph vs es src dst}
  {B : Tape.Engine G (E ⊕ I) T}

private theorem matched_batch (s : Plan G) (q J h : ℕ) (τ : ℝ) (z : Draw V)
    (room : q ≤ 2^h) :
    let p := probes V q J τ
    (Metered.batch q h es (Tape.sample s p z)).1 = Tape.estimate s p z := by
  have eq : (List.range q).length ≤ 2^h := by simpa using room
  dsimp only [Metered.batch,Tape.estimate,probes]
  funext e
  exact middle_eq _ _ _ eq

theorem matched_medians (s : Plan G) (d c : ℕ) (τ : ℝ) (z : Draw V) :
    let p := experiment V vs.length d c τ
    (Metered.medians vs.length d c es (Tape.sample s p z)).1 = Tape.estimate s p z := by
  unfold Metered.medians experiment
  exact matched_batch s _ _ _ τ z (probe_room vs.length d c)

/-- Distribution computed by the same scalar normalization as in the game. -/
def distribution (B : Tape.Engine G (E ⊕ I) T) (s : State vs E I T) (j : E ⊕ I) :=
  s.w j / total B.js s.w

theorem distribution_ready (B : Tape.Engine G (E ⊕ I) T) (s : State vs E I T) :
    Persistent.Call vs es src dst B.js B.q B.u B.base (factor vs) (ell vs)
      s.w s.X (distribution B s) (B.plan s).lam (B.plan s).load (B.plan s).x := by
  obtain ⟨p,h⟩ := B.ready s
  have eq : distribution B s = p := by
    funext j
    have nz : total B.js s.w ≠ 0 := by
      intro zero
      have pos := s.positive j
      rw [h.norm,zero,zero_mul] at pos
      exact (lt_irrefl _) pos
    unfold distribution
    exact (div_eq_iff nz).mpr ((h.norm j).trans (mul_comm _ _))
  exact eq.symm ▸ h

/-- Read the first successful power iterate or all sketch samples. The
    frame uses the true computed vector and never has to guess a branch. -/
def frame (B : Tape.Engine G (E ⊕ I) T) (d c : ℕ) (τ : ℝ)
    (s : State vs E I T) (z : Draw V) : Metered.Frame V E I vs.length d c := by
  classical
  let p := experiment V vs.length d c τ
  let a := B.plan s
  exact if h : Tape.Found a p z then
      .sweep (distribution B s) (Tape.hitIndex h) a.x.c
        (Tape.power a (p.start z) ((Tape.hitIndex h).val+1))
    else .update (distribution B s) s.w (Tape.sample a p z)

variable [DecidableEq E] [DecidableEq I]

/-- Evaluate one frame with the static incidence stream and capacity table. -/
def evaluate (B : Tape.Engine G (E ⊕ I) T) (is : List I) (ls : List L)
    (owner : L → V → Option I) (d c sdd : ℕ) :=
  let xs := entries es src dst ls owner
  Metered.turn vs es src dst is xs (capacities xs B.u).1 B.u B.K d c sdd

theorem price_match (B : Tape.Engine G (E ⊕ I) T)
    (lay : Layout vs is test ls owner) (bj : B.js = tests es is)
    (bq : B.q = Persistent.tests vs es src dst B.u test)
    (bb : B.base = uniform es) (s : State vs E I T) :
    let xs := entries es src dst ls owner
    (Metered.pricePass xs (capacities xs B.u).1 B.u (uniform es) (distribution B s)).1 =
      (B.plan s).lam := by
  funext e
  have h := (distribution_ready B s).price e
  rw [bj,bq,bb] at h
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  exact (Metered.price_spec G lay B.u (uniform es) (distribution B s) e).trans h.symm

theorem fast_match (B : Tape.Engine G (E ⊕ I) T)
    (lay : Layout vs is test ls owner)
    (bq : B.q = Persistent.tests vs es src dst B.u test)
    (d c : ℕ) (τ : ℝ) (s : State vs E I T) (z : Draw V) (rest : List T) :
    let p := experiment V vs.length d c τ
    let xs := entries es src dst ls owner
    let samples := Tape.sample (B.plan s) p z
    let a := Metered.fast vs.length d c es xs (capacities xs B.u).1 B.u B.K s.w samples
    a.1.1 = Tape.estimate (B.plan s) p z ∧ a.1.2 = (B.update p s z rest).w := by
  let p := experiment V vs.length d c τ
  let samples := Tape.sample (B.plan s) p z
  have med := matched_medians (B.plan s) d c τ z
  have eq := (Metered.fast_spec G lay d c B.u B.K s.w samples).2
  refine ⟨med,eq.trans ?_⟩
  dsimp only [Metered.fast,Tape.Engine.update]
  unfold samples p
  rw [med,bq]

/-- Prices and all three state components agree at every non-idle call.
    The comparison uses the particular frame extracted from this step. -/
theorem turn (B : Tape.Engine G (E ⊕ I) T)
    (lay : Layout vs is test ls owner) (density : es.length ≤ vs.length^2)
    (bj : B.js = tests es is) (bq : B.q = Persistent.tests vs es src dst B.u test)
    (bb : B.base = uniform es) (d c sdd : ℕ) (τ : ℝ)
    (s : State vs E I T) (active : s.labels ≠ []) (z : Draw V) :
    let p := experiment V vs.length d c τ
    let answer := evaluate B is ls owner d c sdd (frame B d c τ s z)
    answer.price = (B.plan s).lam ∧
      move (forget s) answer = forget (B.turn p s z) := by
  classical
  let p := experiment V vs.length d c τ
  have prices := price_match B lay bj bq bb s
  cases queue : s.labels with
  | nil => exact False.elim (active queue)
  | cons a rest =>
    by_cases hit : Tape.Found (B.plan s) p z
    · have actual := B.turn_hit p queue hit
      have cut := Tape.swept_eq B.n (B.plan s) p z hit density
      dsimp only [frame]
      rw [dite_eq_left hit,actual]
      refine ⟨prices,?_⟩
      dsimp only [move,forget,evaluate,Metered.turn,Metered.slow]
      rw [cut]
    · have actual := B.turn_miss p queue hit
      have weights := (fast_match B lay bq d c τ s z rest).2
      dsimp only [frame]
      rw [dite_eq_right hit,actual]
      refine ⟨prices,?_⟩
      dsimp only [move,forget,evaluate,Metered.turn]
      rw [weights,queue]
      rfl

omit [DecidableEq E] [DecidableEq I] in
/-- Frames in execution order. The countdown convention matches the tape
    indexing in Tape.Engine.stage. No frames are emitted after termination. -/
def frames (B : Tape.Engine G (E ⊕ I) T) (d c : ℕ) (τ : ℝ) :
    ℕ → State vs E I T → (ℕ → Draw V) → List (Metered.Frame V E I vs.length d c)
  | 0, _, _ => []
  | k+1, s, z =>
    if s.labels.isEmpty then []
    else frame B d c τ s (z k) ::
      frames B d c τ k (B.turn (experiment V vs.length d c τ) s (z k)) z

omit [DecidableEq E] [DecidableEq I] in
theorem length (B : Tape.Engine G (E ⊕ I) T) (d c : ℕ) (τ : ℝ)
    (N : ℕ) (s : State vs E I T) (z : ℕ → Draw V) :
    (frames B d c τ N s z).length ≤ N := by
  induction N generalizing s with
  | zero => simp [frames]
  | succ k ih =>
    rw [frames]
    split
    · simp
    · rw [List.length_cons]
      exact Nat.succ_le_succ (ih _)

/-- Feed each measured result into the raw state. -/
def play (B : Tape.Engine G (E ⊕ I) T) (is : List I) (ls : List L)
    (owner : L → V → Option I) (d c sdd : ℕ) (s : Raw V E I T)
    (fs : List (Metered.Frame V E I vs.length d c)) :=
  fs.foldl (fun cur fr => move cur (evaluate B is ls owner d c sdd fr)) s

theorem play_eq (B : Tape.Engine G (E ⊕ I) T)
    (lay : Layout vs is test ls owner) (density : es.length ≤ vs.length^2)
    (bj : B.js = tests es is) (bq : B.q = Persistent.tests vs es src dst B.u test)
    (bb : B.base = uniform es) (d c sdd : ℕ) (τ : ℝ)
    (N : ℕ) (s : State vs E I T) (z : ℕ → Draw V) :
    play B is ls owner d c sdd (forget s) (frames B d c τ N s z) =
      forget (B.stage (experiment V vs.length d c τ) N s z 0) := by
  induction N generalizing s with
  | zero => rfl
  | succ k ih =>
    by_cases idle : s.labels = []
    · rw [B.idle _ _ _ _ idle]
      simp [play,frames,idle]
    · have h : s.labels.isEmpty = false := by simpa
      have step := (turn B lay density bj bq bb d c sdd τ s idle (z k)).2
      rw [Tape.Engine.stage,ite_eq_right (by omega),frames,ite_eq_right (by simp [h])]
      unfold play
      rw [List.foldl_cons,step]
      exact ih _

/-- Counted postprocessing produces exactly the controller's output,
    including timeouts. The result applies to every tape, so it also
    applies after a deterministic rounding of the draws. -/
theorem horizon (B : Tape.Engine G (E ⊕ I) T)
    (lay : Layout vs is test ls owner) (density : es.length ≤ vs.length^2)
    (bj : B.js = tests es is) (bq : B.q = Persistent.tests vs es src dst B.u test)
    (bb : B.base = uniform es) (d c setup sdd : ℕ) (τ : ℝ)
    (s : State vs E I T) (z : ℕ → Draw V) :
    let N := limit es is B.K
    let p := experiment V vs.length d c τ
    let fs := frames B d c τ N s z
    let counts := Metered.bill vs es src dst is ls owner B.u B.K d c setup sdd fs
    output (play B is ls owner d c sdd (forget s) fs) =
        (B.output p N s z).map Subtype.val ∧
    counts.1 ≤ solves vs es is B.K d c ∧
    counts.2 ≤ totalCost vs es src dst is ls owner B.K d c setup sdd := by
  refine ⟨?_, Metered.bill_bound density src dst is ls owner B.u B.K d c setup sdd _
    (length B d c τ _ s z)⟩
  rw [play_eq B lay density bj bq bb,finish]
  rfl

theorem charged (B : Tape.Engine G (E ⊕ I) T)
    (lay : Layout vs is test ls owner) (density : es.length ≤ vs.length^2)
    (bj : B.js = tests es is) (bq : B.q = Persistent.tests vs es src dst B.u test)
    (bb : B.base = uniform es) (d c setup sdd : ℕ) (τ : ℝ)
    (hd : 1 ≤ d) (ne : is ≠ []) (top : B.K ≤ ((bits vs.length ^ d : ℕ) : ℝ))
    (levels : ls.length ≤ bits vs.length ^ d)
    (setup_le : setup ≤ (vs.length + es.length) * bits vs.length ^ d)
    (sdd_le : sdd ≤ (vs.length + es.length) * bits vs.length ^ d)
    (s : State vs E I T) (z : ℕ → Draw V) :
    let N := limit es is B.K
    let p := experiment V vs.length d c τ
    let fs := frames B d c τ N s z
    let counts := Metered.bill vs es src dst is ls owner B.u B.K d c setup sdd fs
    output (play B is ls owner d c sdd (forget s) fs) =
        (B.output p N s z).map Subtype.val ∧
    counts.1 ≤ 400 * (3*d+c+4) * (bits vs.length ^ d)^4 ∧
    counts.2 ≤ 10000 * (3*d+c+4)^2 * (vs.length + es.length) * (bits vs.length ^ d)^5 := by
  obtain ⟨eq,systems,work⟩ := horizon B lay density bj bq bb d c setup sdd τ s z
  have h := budget G lay d c hd B.n density ne B.lower top levels setup sdd setup_le sdd_le
  exact ⟨eq, systems.trans h.1,work.trans h.2⟩

end UniformCut.MatchTurn
