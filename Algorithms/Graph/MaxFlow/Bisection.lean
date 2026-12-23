import Algorithms.Graph.MaxFlow.Threshold
import Algorithms.Graph.MaxFlow.ResidentGame
import Algorithms.Graph.FairFlow.ForestProgram

/-! The adaptive RAM loop. The counter is a field value. Every round
executes both the resident saddle solve and a certified threshold decision.
The nested peak-space estimate is paid once, independent of both counts. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Search
open MatrixAlgorithms MatrixAlgorithms.Workspace LevelOrder Decision RAMLib.BoxSimplex.Pages
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {G : Network V E} {ps : List (V → V)} {s t : V} {l r ε K : ℝ}
  {T L Y a b w i : ℕ} {x d : Machine} {f : E → ℝ} {S : Finset V}

structure Core (G : Network V E) (ps : List (V → V)) (s t : V) (ε : ℝ)
    (T L Y w a b : ℕ) (x : Machine) : Prop extends Balance.Inputs G (tests ps) T w a x where
  game : Compact.Source G ps T L Y w a b x
  half : get x 41 = .inr (1/2)
  two : get x 42 = .inr 2
  minus : get x 43 = .inr (-1)
  left : get x 47 = .inl (base b (xp 2))
  right : get x 48 = .inl (base b (yp 2))
  double : get x 51 = .inr (2*(ε/2))
  limit : get x 61 = .inr (L : ℝ)
  rounds : get x 62 = .inr (calls L Y)
  term : Stored a x 16 (COO.flatten (Network.pair s t 1))
  forest : Balance.ForestScan.Source G a x
  room : 4*Fintype.card V+1 ≤ a

theorem Core.keep (h : Core G ps s t ε T L Y w a b x) (ready : Workspace.Ready w a d)
    (f : PageRange a x d 56 1 17) (upper : ∀ j, (60 : Workspace.Slot) < j → get d j = get x j) :
    Core G ps s t ε T L Y w a b d := by
  have ok : Balance.Inputs G (tests ps) T w a d :=
    ⟨ready,(f.regs _ (by decide)).trans h.vertices,(f.regs _ (by decide)).trans h.edges,
      (f.regs _ (by decide)).trans h.tests,(f.regs _ (by decide)).trans h.zero,
      (f.regs _ (by decide)).trans h.one,(f.regs _ (by decide)).trans h.rateAt,
      (f.regs _ (by decide)).trans h.count,f.packed h.net (by decide) (by decide),
      h.testsAt.keep (fun r => f.packed r (by decide) (by decide)),
      f.vector h.capacities (by decide) (by decide),h.vsize,h.isize⟩
  have game : Compact.Source G ps T L Y w a b d :=
    ⟨ready,h.game.fit,h.game.first.keep (fun r => f.packed r (by decide) (by decide)),
      h.game.second.keep (fun r => f.packed r (by decide) (by decide)),
      f.packed h.game.bank (by decide) (by decide)⟩
  have forest : Balance.ForestScan.Source G a d :=
    ⟨h.forest.raw.keep (fun j lo hi => f.mem j ((base_mono _ (by decide)).trans lo)
      (hi.trans_le (base_mono _ (by decide)))),(f.regs _ (by decide)).trans h.forest.limit,
      (f.regs _ (by decide)).trans h.forest.top⟩
  exact ⟨ok,game,(f.regs _ (by decide)).trans h.half,(f.regs _ (by decide)).trans h.two,
    (f.regs _ (by decide)).trans h.minus,(f.regs _ (by decide)).trans h.left,
    (f.regs _ (by decide)).trans h.right,(f.regs _ (by decide)).trans h.double,
    (upper _ (by decide)).trans h.limit,(upper _ (by decide)).trans h.rounds,
    f.vector h.term (by decide) (by decide),forest,h.room⟩

theorem Core.band (h : Core G ps s t ε T L Y w a b x) (e : Band a x d 56 60 17) :
    Core G ps s t ε T L Y w a b d :=
  h.keep (e.ready (by decide) h.ready) (e.toReserved.window 1 le_rfl) e.upper

def midpoint : Workspace.Program := .seq (addTo 59 56 57) (mulTo 59 59 41)

def advance : Workspace.Program := .seq midpoint (.seq Compact.game Decision.step)

def cost (G : Network V E) (ps : List (V → V)) (n : ℕ) :=
  2+(Compact.gameBill (tests ps) (Fintype.card E) (Fintype.card (Signed ps)) n +
    Decision.time G (tests ps))

def work (G : Network V E) (ps : List (V → V)) (T L Y : ℕ) :=
  cost G ps (Compact.timeBound (Fintype.card E) (Fintype.card (Signed ps))
    (Fintype.card (BoxSimplex.Slot E ps))
    (RAMLib.BoxSimplex.squarings L (iterations T Y (Fintype.card (Signed ps))))
    (iterations T Y (Fintype.card (Signed ps))))

def peak (G : Network V E) (ps : List (V → V)) (T L Y b : ℕ) :=
  cost G ps (Compact.spaceBound (Fintype.card E) (Fintype.card (Signed ps))
    (Fintype.card (BoxSimplex.Slot E ps))
    (RAMLib.BoxSimplex.squarings L (iterations T Y (Fintype.card (Signed ps)))) b)

theorem advance_spec (h : Core G ps s t ε T L Y w a b x)
    (cp : Checkpoint G (tests ps) s t ε K i a l r S f x)
    (hk : 1 ≤ K) (ratio : G.Ratio L) (wide : 4*K ≤ T)
    (pos : 0 < ε) (hi : ε ≤ 1) (inv : 1/ε ≤ Y) :
    ∃ e, Clock.Checked w advance x e (work G ps T L Y) (peak G ps T L Y b) ∧
      Core G ps s t ε T L Y w a b e ∧ get e 44 = get x 44 ∧ get e 60 = get x 60 ∧
      (∀ j, 64+32*a ≤ j → e.mem j = x.mem j) ∧
      ∃ lo upper A g, Checkpoint G (tests ps) s t ε K (i+1) a lo upper A g e := by
  let q := (l+r)/2
  have add := addTo_spec w 59 cp.low cp.high
  have mul := mulTo_spec w 59 (get_put x 59 (l+r))
    ((get_other _ _ (by decide : (41 : Workspace.Slot) ≠ 59)).trans h.half)
  rw [show (l+r)*(1/2) = q by unfold q; ring] at mul
  let m := put (put x 59 (l+r)) 59 q
  have start : Exec w midpoint x m 2 := add.seq mul
  have pre := (((Before.refl (a := a) x 20).band 59 59).set le_rfl le_rfl (l+r)).set le_rfl le_rfl q
  have current : Core G ps s t ε T L Y w a b m := h.band
    (pre.relax (by decide) (by decide) (by decide))
  obtain ⟨d,go,y,z,reg,fr⟩ := current.game.game_spec current.toInputs current.term
    current.left current.right (get_put ..) cp.mid
  have next := current.keep (current.ready.keep reg)
    ⟨fun j _ => congrFun reg j,fun j lo hi => fr.mem j lo (hi.trans_le (base_mono _ (by decide))),
      fr.high⟩ (fun j _ => congrFun reg j)
  have cp' : Checkpoint G (tests ps) s t ε K i a l r S f d :=
    ⟨(congrFun reg _).trans ((pre.regs _ (by decide)).trans cp.low),
      (congrFun reg _).trans ((pre.regs _ (by decide)).trans cp.high),
      fr.vector (pre.vector cp.side (by decide)) (by decide) (by decide),
      fr.vector (pre.vector cp.raw (by decide)) (by decide) (by decide),
      cp.pos,cp.le,cp.bound,cp.claim⟩
  obtain ⟨e,decide,g,check⟩ := step_spec next.toInputs next.room next.term next.minus cp'
    ((congrFun reg _).trans (get_put ..)) y z hk pos hi (by
      intro ctrl
      let _ := tests_nonempty cp.mid.ne ctrl
      exact acceleratedQuery_spec hk ratio wide pos inv (tests ps) s t cp.mid.nn cp.mid.total)
  exact ⟨_,(go.appendWithin decide).prepend start.within,
    next.band (g.relax le_rfl (by decide) le_rfl),
    (g.regs _ (by decide)).trans ((congrFun reg _).trans (pre.regs _ (by decide))),
    (g.upper _ (by decide)).trans ((congrFun reg _).trans (pre.upper _ (by decide))),
    fun j hj => (g.high j hj).trans ((fr.high j hj).trans (pre.high j hj)),check⟩

def loop : Workspace.Program := counted 62 38 60 advance

def loopTime (G : Network V E) (ps : List (V → V)) (T L Y : ℕ) :=
  1+(calls L Y*(work G ps T L Y+1+2)+2)

def loopSpace (G : Network V E) (ps : List (V → V)) (T L Y a b : ℕ) :=
  1+((64+32*a)+(peak G ps T L Y b+1+2))

theorem loop_spec (h : Core G ps s t ε T L Y w a b x)
    (cp : Checkpoint G (tests ps) s t ε K 0 a l r S f x)
    (hk : 1 ≤ K) (ratio : G.Ratio L) (wide : 4*K ≤ T)
    (pos : 0 < ε) (hi : ε ≤ 1) (inv : 1/ε ≤ Y) :
    ∃ e, Clock.Checked w loop x e (loopTime G ps T L Y) (loopSpace G ps T L Y a b) ∧
      Core G ps s t ε T L Y w a b e ∧ get e 44 = get x 44 ∧ (∀ j, 64+32*a ≤ j → e.mem j = x.mem j) ∧
      ∃ lo upper A g, Checkpoint G (tests ps) s t ε K (calls L Y) a lo upper A g e := by
  let I (i : ℕ) (d : Machine) := Core G ps s t ε T L Y w a b d ∧ get d 44 = get x 44 ∧
    (∀ j, 64+32*a ≤ j → d.mem j = x.mem j) ∧
    ∃ lo upper A g, Checkpoint G (tests ps) s t ε K i a lo upper A g d
  apply checked_counted (a := a) (body := advance) (n := calls L Y)
    (b := work G ps T L Y) (B := peak G ps T L Y b) 62 38 60 I
    ⟨h,rfl,fun _ _ => rfl,_,_,_,_,cp⟩ (fun _ _ hm => ⟨hm.1.rounds,hm.1.one⟩)
  · rintro i d ⟨core,reg,mem,l,r,S,f,ok⟩ v
    have fr := ((Before.refl (a := a) d 20).band 60 60).set le_rfl le_rfl v
    exact ⟨core.band (fr.relax (by decide) le_rfl (by decide)),(fr.regs _ (by decide)).trans reg,mem,l,r,S,f,
      ⟨(fr.regs _ (by decide)).trans ok.low,(fr.regs _ (by decide)).trans ok.high,
        fr.vector ok.side (by decide),fr.vector ok.raw (by decide),ok.pos,ok.le,ok.bound,ok.claim⟩⟩
  rintro i d ⟨core,reg,mem,l,r,S,f,ok⟩ _ _
  obtain ⟨e,go,next,eq,idx,high,checkpoint⟩ := advance_spec core ok hk ratio wide pos hi inv
  exact ⟨_,go,⟨next,eq.trans reg,fun j hj => (high j hj).trans (mem j hj),checkpoint⟩,idx,high⟩

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Search
