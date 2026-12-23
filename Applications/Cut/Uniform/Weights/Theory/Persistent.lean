/-
  A single state machine for every scale, as on lecture pp. 18 and 24.
  A sweep consumes no fast-round label and leaves the weights unchanged.
  An update consumes one label and keeps the same cut. The type of labels
  is used only to index the history, never to choose a response.
-/
import Applications.Cut.Uniform.Reference.Theory.Deterministic

namespace UniformCut.Persistent
open Std Lean.Grind CutCertificate Sides Scale
variable {V E R T I J : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R] [DecidableEq V]

/-- All information required at the start of a single call. -/
structure Call (vs : List V) (es : List E) (src dst : E → V)
    (js : List J) (q : J → E → R) (u base : E → R) (A ell : R)
    (w : J → R) (X : Side R vs) (p : J → R) (lam load : E → R)
    (x : Walk V E R) : Prop where
  norm : ∀ j, w j = total js w * p j
  price : ∀ e, 2 * lam e = base e + total js (fun j => p j * q j e)
  scale : ∀ e, value vs es u src dst X * x.c e = 2*A*u e
  valid : Valid vs es src dst ell lam load x
  nn : ∀ e, 0 ≤ load e

/-- Legal sweeps always give the chosen cut as an actual threshold set. -/
def SweepStep (vs : List V) (es : List E) (src dst : E → V)
    (x : Walk V E R) (A : R) (Y : Side R vs) : Prop :=
  ∃ (f : V → R) (m : R) (b : Bool) (r : R),
    total vs f = 0 ∧ 0 < total vs (fun i => f i * f i) ∧
    total es (fun e => x.w e * ((f (src e)-f (dst e))*(f (src e)-f (dst e)))) ≤
      total vs (fun i => f i * f i) ∧
    Sweep.Median vs (fun i => f i-m) ∧ 0 ≤ r ∧
    Y.val = selected vs b (fun i => f i-m) r ∧
    Sweep.Good vs es src dst x.c A (Sweep.side b (fun i => f i-m) r)

inductive Run (vs : List V) (es : List E) (src dst : E → V)
    (js : List J) (q : J → E → R) (u base : E → R) (A ell K : R) :
    (J → R) → List T → Side R vs → Nat → Side R vs → Prop where
  | done (w X) : Run vs es src dst js q u base A ell K w [] X 0 X
  | sweep {w a ts X p lam load x Y n Z} :
    Call vs es src dst js q u base A ell w X p lam load x →
    SweepStep vs es src dst x A Y →
    Run vs es src dst js q u base A ell K w (a :: ts) Y n Z →
    Run vs es src dst js q u base A ell K w (a :: ts) X (n+1) Z
  | update {w a ts X p lam load x} {r : E → R} {n Z} :
    Call vs es src dst js q u base A ell w X p lam load x →
    Slow.Gap vs (Voltages.applyP vs x.P) →
    (∀ e, load e ≤ 2*r e+2) → (∀ e, r e ≤ 2*load e+1) →
    Run vs es src dst js q u base A ell K
      (Weights.step K w (Pricing.score es q (fun e => Pricing.sketch (r e)))) ts X n Z →
    Run vs es src dst js q u base A ell K w (a :: ts) X n Z

variable {vs : List V} {es : List E} {src dst : E → V} {u base : E → R}
  {A ell K : R} {L : R → R} {w : J → R} {q : J → E → R} {js : List J}
  {ts : List T} {X Y Z : Side R vs} {n : Nat}

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem Run.path (run : Run vs es src dst js q u base A ell K w ts X n Z) :
    Search.Prefix (Improves vs es src dst u A) X n Z := by
  induction run with
  | done => exact .nil
  | update _ _ _ _ _ ih => exact ih
  | sweep call sweep _ ih =>
    obtain ⟨f,m,b,r,_,_,_,_,hr,hY,good⟩ := sweep
    exact .step ⟨_,(fun i => f i-m),b,r,call.scale,hr,hY,good⟩ ih

theorem next_call (g : Graph vs es src dst) (par : Parameters vs A ell L)
    (conn : Network.Connected es src dst)
    (incident : ∀ i, ∃ e, e ∈ es ∧ (src e = i ∨ dst e = i))
    (k : Nat) (enough : total vs (fun _ => (1:R)) ≤ (2:R)^(2^k:Nat))
    (hu : ∀ e, 0 < u e) (ne : js ≠ []) (bp : ∀ e, 0 < base e) (bu : total es base = 1)
    (qp : ∀ j e, 0 ≤ q j e) (qu : ∀ j, total es (q j) = 1)
    (pos : ∀ j, 0 < w j) (X : Side R vs) :
    ∃ p lam load x, Call vs es src dst js q u base A ell w X p lam load x := by
  let H := value vs es u src dst X
  have hp : 0 < H := value_pos g conn hu X
  let c := fun e => H⁻¹ * (2 * A * u e)
  have cp : ∀ e, 0 < c e := fun e => OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr hp)
    (OrderedRing.mul_pos (show 0 < 2*A by have := par.apos; grind) (hu e))
  obtain ⟨p, lam, norm, price, hl, unit⟩ := Adaptive.prices es js q base w ne pos bp bu qp qu
  obtain ⟨x,l,same,v,nn⟩ := exists_walk g par conn incident k enough c lam cp hl unit
  refine ⟨p,lam,l,x,norm,price,?_,v,nn⟩
  intro e
  change H * x.c e = 2*A*u e
  rw [same]
  unfold c
  rw [← Semiring.mul_assoc, Field.mul_inv_cancel (Preorder.ne_of_gt hp), Semiring.one_mul]

theorem if_slow (g : Graph vs es src dst) (par : Parameters vs A ell L)
    {lam load : E → R} {x : Walk V E R}
    (v : Valid vs es src dst ell lam load x)
    (bad : ¬ Slow.Gap vs (Voltages.applyP vs x.P)) :
    ∃ Y, SweepStep vs es src dst x A Y := by
  unfold Slow.Gap at bad
  obtain ⟨f,hf⟩ := Classical.not_forall.mp bad
  obtain ⟨center,fail⟩ := Classical.not_imp.mp hf
  obtain ⟨zero, nz, low⟩ := Slow.witness vs es src dst x.w (Voltages.applyP vs x.P)
    g.ndV g.allV (Network.solves vs es src dst _ _ g.ndV g.allV v.equation) f center fail
  obtain ⟨m,med⟩ := Sweep.median vs (Voltages.applyP vs x.P f)
  obtain ⟨b,r,hr,good⟩ := Slow.cheap_at vs es src dst x.c x.w lam x.h _ x.alpha x.beta A ell m
    g.allV (fun e => Preorder.le_of_lt (v.capPos e)) v.incidence v.ratePos v.occupation v.rate
    v.dominates par.apos (Preorder.le_of_lt par.ellpos) par.factor zero nz med low
  obtain ⟨Y,sel,_⟩ := good_side g b (fun i => Voltages.applyP vs x.P f i - m) r good
  exact ⟨Y,_,m,b,r,zero,nz,low,med,hr,sel,good⟩

theorem reduction (g : Graph vs es src dst) (conn : Network.Connected es src dst)
    (hu : ∀ e, 0 < u e) (ha : 0 < A)
    {lam load : E → R} {x : Walk V E R} {p : J → R}
    (call : Call vs es src dst js q u base A ell w X p lam load x)
    (sweep : SweepStep vs es src dst x A Y) :
    2 * value vs es u src dst Y ≤ value vs es u src dst X := by
  obtain ⟨f,m,b,r,_,_,_,_,_,sel,good⟩ := sweep
  obtain ⟨Z,sz,cheap⟩ := good_side g b (fun i => f i-m) r good
  rw [show Y = Z from Subtype.ext (sel.trans sz.symm)]
  exact rescale Z (value_pos g conn hu X) ha call.scale cheap

/-- Double induction on remaining fast calls and possible improvements.
    For existence choose exact estimates. Correctness below allows errors. -/
theorem exists_run (g : Graph vs es src dst) (par : Parameters vs A ell L)
    (conn : Network.Connected es src dst)
    (incident : ∀ i, ∃ e, e ∈ es ∧ (src e = i ∨ dst e = i))
    (k : Nat) (enough : total vs (fun _ => (1:R)) ≤ (2:R)^(2^k:Nat))
    (hu : ∀ e, 0 < u e) (ne : js ≠ []) (bp : ∀ e, 0 < base e) (bu : total es base = 1)
    (qp : ∀ j e, 0 ≤ q j e) (qu : ∀ j, total es (q j) = 1)
    (hK : 1 ≤ K) (pos : ∀ j, 0 < w j) (ts : List T)
    (fuel : Nat) (room : ∀ Y, value vs es u src dst X < 2^fuel * value vs es u src dst Y) :
    ∃ n Z, Run vs es src dst js q u base A ell K w ts X n Z := by
  induction ts generalizing X w fuel with
  | nil => exact ⟨_,_,.done _ _⟩
  | cons a ts tail =>
    induction fuel generalizing X with
    | zero =>
      have h := room X
      rw [Semiring.pow_zero] at h
      grind
    | succ f step =>
      obtain ⟨p, lam, l, x, call⟩ :=
        next_call g par conn incident k enough hu ne bp bu qp qu pos X
      by_cases gap : Slow.Gap vs (Voltages.applyP vs x.P)
      · have nextpos := Adaptive.positive_update es q l K w hK pos qp
        obtain ⟨n,Z,run⟩ := tail nextpos (f+1) room
        exact ⟨n,Z,.update (r := l) call gap
          (fun e => by have := call.nn e; grind)
          (fun e => by have := call.nn e; grind) run⟩
      · obtain ⟨Y,sy⟩ := if_slow g par call.valid gap
        have gain := reduction g conn hu par.apos call sy
        have room' (Z) : value vs es u src dst Y < 2^f * value vs es u src dst Z := by
          have top := room Z
          rw [Semiring.pow_succ] at top
          grind
        obtain ⟨n,Z,run⟩ := step room'
        exact ⟨n+1,Z,.sweep call sy run⟩

theorem Run.monotone (run : Run vs es src dst js q u base A ell K w ts X n Z)
    (g : Graph vs es src dst) (conn : Network.Connected es src dst)
    (hu : ∀ e, 0 < u e) (ha : 0 < A) :
    value vs es u src dst Z ≤ value vs es u src dst X := by
  induction run with
  | done => exact le_refl _
  | update _ _ _ _ _ ih => exact ih
  | @sweep w a ts X p lam load x Y n Z call sweep _ ih =>
    have gain := reduction g conn hu ha call sweep
    have := value_pos g conn hu Y
    grind

variable [DecidableEq T]

/-- Project an interleaving of sweeps and updates onto its update labels.
    All historical loads are interpreted at their original prices. -/
theorem Run.extract (run : Run vs es src dst js q u base A ell K w ts X n Z)
    (g : Graph vs es src dst) (conn : Network.Connected es src dst)
    (hu : ∀ e, 0 < u e) (ha : 0 < A) (nd : ts.Nodup)
    (c : E → R) (scale : ∀ e, value vs es u src dst Z * c e = 2*A*u e) :
    ∃ (p : T → J → R) (lam load r : T → E → R) (walk : T → Walk V E R),
      Weights.Trace js K (fun t => Pricing.score es q (fun e => Pricing.sketch (r t e))) p ts w ∧
      ∀ t, t ∈ ts →
       (∀ e, 2*lam t e = base e + total js (fun j => p t j * q j e)) ∧
       (∀ e, 0 ≤ load t e) ∧ (∀ e, load t e ≤ 2*r t e+2) ∧ (∀ e, r t e ≤ 2*load t e+1) ∧
       (∀ e, (walk t).c e ≤ c e) ∧ Valid vs es src dst ell (lam t) (load t) (walk t) ∧
       Slow.Gap vs (Voltages.applyP vs (walk t).P) := by
  induction run with
  | done =>
    let d : Walk V E R := ⟨c,c,c,fun _ => 0,fun _ => 0,fun _ => 0,fun _ _ => 0⟩
    exact ⟨fun _ _ => 0,fun _ => c,fun _ => c,fun _ => c,fun _ => d,
      trivial,by intro t ht; cases ht⟩
  | sweep _ _ _ ih => exact ih nd scale
  | @update w a ts X p₀ l₀ u₀ x r₀ n Z call gap lo hi tail ih =>
    obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨p,lam,load,r,walk,tr,ok⟩ := ih nd' scale
    have stored (e : E) : x.c e ≤ c e := by
      have d := OrderedRing.mul_le_mul_of_nonneg_right (tail.monotone g conn hu ha)
        (Preorder.le_of_lt (call.valid.capPos e))
      apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (value_pos g conn hu Z)).mp
      rw [scale, ← call.scale]
      exact d
    let p' := fun t => if t = a then p₀ else p t
    let lam' := fun t => if t = a then l₀ else lam t
    let load' := fun t => if t = a then u₀ else load t
    let r' := fun t => if t = a then r₀ else r t
    let walk' := fun t => if t = a then x else walk t
    have ne : ∀ t, t ∈ ts → t ≠ a := fun t ht h => fresh (h ▸ ht)
    refine ⟨p',lam',load',r',walk',?_,?_⟩
    · rw [Weights.Trace]
      have hp : p' a = p₀ := ite_eq_left rfl
      have hr : r' a = r₀ := ite_eq_left rfl
      rw [hp, hr]
      exact ⟨call.norm, Adaptive.trace_congr tr
        (fun t ht => by simp only [r', ite_eq_right (ne t ht)])
        (fun t ht => (ite_eq_right (ne t ht)).symm)⟩
    · intro t ht
      rcases List.mem_cons.mp ht with eq | mem
      · subst t
        simp only [p',lam',load',r',walk',ite_true]
        exact ⟨call.price,call.nn,lo,hi,stored,call.valid,gap⟩
      · simp only [p',lam',load',r',walk',ite_eq_right (ne t mem)]
        exact ok t mem

variable [DecidableEq E]

def tests (vs : List V) (es : List E) (src dst : E → V)
    (u : E → R) (test : I → Side R vs) :=
  Game.tests (fun i => Start.cut vs es u src dst (test i)) (Current.shares u src dst)

theorem test_laws (g : Graph vs es src dst) (conn : Network.Connected es src dst)
    (hu : ∀ e, 0 < u e) (test : I → Side R vs) :
    let q := tests vs es src dst u test
    (∀ j e, 0 ≤ q j e) ∧ (∀ j, total es (q j) = 1) :=
  Game.test_laws es (fun i => Start.cut vs es u src dst (test i)) (Current.shares u src dst)
    g.allE g.ndE (fun i => Current.concrete_law es _ u src dst
      (fun e => Preorder.le_of_lt (hu e)) (Start.normal g conn hu (test i)))

theorem weights_invariant (test : I → Side R vs) (s : R) (c : E → R)
    (eq : ∀ e, s*c e = u e) :
    Game.tests (fun i => liftCut s (Start.cut vs es u src dst (test i)))
      (Current.shares c src dst) = tests vs es src dst u test := by
  funext j e
  cases j with
  | inl a => rfl
  | inr i =>
    simp only [Game.tests,tests,Current.shares,liftCut]
    have := eq e
    grind

variable {checks : List (E ⊕ I)} {k : Nat} {test : I → Side R vs}

/-- The entire sequence gives one certificate at the final scale. -/
theorem Run.stops (g : Graph vs es src dst) (par : Parameters vs A ell L)
    (conn : Network.Connected es src dst) (hu : ∀ e, 0 < u e)
    (sch : Schedule vs es ts checks K L base k)
    (run : Run vs es src dst checks (tests vs es src dst u test) u base A ell K
      (fun _ => 1) ts X n Z) :
    Stops vs es src dst ts checks K A ell L base u test Z := by
  let H := value vs es u src dst Z
  let z := (2*A)⁻¹ * H
  have a : 0 < 2*A := by have := par.apos; grind
  have hz : 0 < z := OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr a)
    (value_pos g conn hu Z)
  have eq : 2*A*z = H := by
    unfold z
    rw [← Semiring.mul_assoc, Field.mul_inv_cancel (Preorder.ne_of_gt a), Semiring.one_mul]
  let c := fun e => z⁻¹ * u e
  have xd : ∀ e, z * c e = u e := by
    intro e
    unfold c
    rw [← Semiring.mul_assoc, Field.mul_inv_cancel (Preorder.ne_of_gt hz), Semiring.one_mul]
  have sc : ∀ e, H*c e = 2*A*u e := by
    intro e
    rw [← eq, Semiring.mul_assoc (2*A), xd]
  obtain ⟨p,lam,load,r,walk,tr,ok⟩ := run.extract g conn hu par.apos sch.nd c sc
  have h := fun t => ok t (sch.allT t)
  refine ⟨z,c,hz,xd,eq,p,lam,load,r,walk,?_,fun t => (h t).2.2.2.2.1,
    fun t => (h t).2.2.2.2.2.1, fun t => (h t).2.2.2.2.2.2⟩
  rw [weights_invariant test z c xd]
  exact ⟨sch.rounds,sch.enough,sch.allT,sch.allJ,sch.nonempty,
    fun e => Preorder.le_of_lt (sch.bp e),sch.bu,fun t => (h t).1,fun t => (h t).2.1,
    fun t => (h t).2.2.1,fun t => (h t).2.2.2.1,tr⟩

/-- The guarantee holds for every minimizing test, including ties. -/
theorem persistent_of_best (g : Graph vs es src dst) (par : Parameters vs A ell L)
    (conn : Network.Connected es src dst)
    (incident : ∀ i, ∃ e, e ∈ es ∧ (src e = i ∨ dst e = i))
    (sch : Schedule vs es ts checks K L base k)
    (hu : ∀ e, 0 < u e) (ha : 1 ≤ 2*A) (hK : 1 ≤ K)
    (i : I) (best : ∀ j, value vs es u src dst (test i) ≤ value vs es u src dst (test j))
    (cover : ∀ S : Side R vs, Covers vs (Start.cut vs es u src dst S)
      (fun i => Start.cut vs es u src dst (test i)) K)
    (fuel : Nat) (budget : K < 2^fuel) :
    (∃ n Z, Run vs es src dst checks (tests vs es src dst u test) u base A ell K
        (fun _ => 1) ts (test i) n Z) ∧
      ∀ n Z, Run vs es src dst checks (tests vs es src dst u test) u base A ell K
        (fun _ => 1) ts (test i) n Z →
        n < fuel ∧ (2:R)^n ≤ K ∧
          ∀ Y, value vs es u src dst Z ≤ 8528 * A * value vs es u src dst Y := by
  let q := tests vs es src dst u test
  obtain ⟨qp,qu⟩ := test_laws g conn hu test
  have start := fun S => Start.comparison g conn hu test K _ hK
    (Preorder.le_of_lt (value_pos g conn hu (test i))) best S (cover S)
  have decision := Scale.search_oracle g par conn incident sch hK hu ha test (test i) best cover
  have pos := value_pos g conn hu
  refine ⟨?_,?_⟩
  · exact exists_run g par conn incident k sch.iters hu sch.nonempty sch.bp sch.bu qp qu
      hK (fun _ => OrderedRing.zero_lt_one) ts fuel
      (fun y => Preorder.lt_of_le_of_lt (start y) (OrderedRing.mul_lt_mul_of_pos_right budget (pos y)))
  · intro m Y history
    exact ⟨history.path.length_lt pos decision start budget,history.path.factor pos decision start,
      decision.certify Y (history.monotone g conn hu par.apos) (history.stops g par conn hu sch)⟩

/-- One persistent game, including its starting cut and total number of
    improvements. Existence and the guarantee on every accepting run are
    separate assertions. In particular, the final approximation bound
    applies even if choices of valid responses and estimates are adaptive. -/
theorem persistent (g : Graph vs es src dst) (par : Parameters vs A ell L)
    (conn : Network.Connected es src dst)
    (incident : ∀ i, ∃ e, e ∈ es ∧ (src e = i ∨ dst e = i))
    (sch : Schedule vs es ts checks K L base k)
    (hu : ∀ e, 0 < u e) (ha : 1 ≤ 2*A) (hK : 1 ≤ K)
    (is : List I) (ne : is ≠ []) (allI : ∀ i, i ∈ is)
    (cover : ∀ S : Side R vs, Covers vs (Start.cut vs es u src dst S)
      (fun i => Start.cut vs es u src dst (test i)) K)
    (fuel : Nat) (budget : K < 2^fuel) :
    ∃ i, (∀ j, value vs es u src dst (test i) ≤ value vs es u src dst (test j)) ∧
      (∃ n Z, Run vs es src dst checks (tests vs es src dst u test) u base A ell K
        (fun _ => 1) ts (test i) n Z) ∧
      ∀ n Z, Run vs es src dst checks (tests vs es src dst u test) u base A ell K
        (fun _ => 1) ts (test i) n Z →
        n < fuel ∧ (2:R)^n ≤ K ∧
          ∀ Y, value vs es u src dst Z ≤ 8528 * A * value vs es u src dst Y := by
  obtain ⟨i,best,_⟩ := Start.initial g conn hu is test K ne allI hK cover
  exact ⟨i,best,persistent_of_best g par conn incident sch hu ha hK i best cover fuel budget⟩

end UniformCut.Persistent
