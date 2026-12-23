import Algorithms.Graph.MaxFlow.Bisection
import Algorithms.Graph.FairFlow.Discharge

/-! Recover a feasible flow after the final adaptive decision. Reuse
the balance solver's demand repair, forest transfer and normalization
once regardless of the number of bisection steps. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Search
open MatrixAlgorithms MatrixAlgorithms.Workspace LevelOrder Decision Balance
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Network V E} {ps : List (V → V)} {s t : V} {l r ε K : ℝ}
  {T L Y a b w i : ℕ} {x : Machine} {f : E → ℝ} {S : Finset V}

def recover : Workspace.Program :=
  .seq (applyOp 35 34 2 17 18 Edges.incidence.code) <|
    .seq (Balance.discrepancy 56 19) <| .seq (duplicate 34 24 5) correct

def recoveryCost (G : Network V E) (n : ℕ) :=
  (7+(14*Fintype.card E+11))+(discrepancyTime G+
    ((4+(1+(Fintype.card V*7+2)))+correctCost G n))

theorem recover_spec (h : Core G ps s t ε T L Y w a b x)
    (cp : Checkpoint G (tests ps) s t ε K i a l r S f x) (pos : 0 < ε) :
    ∃ e, Clock.Checked w recover x e (recoveryCost G (repairTime G (tests ps) T L))
      (recoveryCost G (repairSpace G (tests ps) a)) ∧
      Inputs G (tests ps) T w a e ∧
      Answer G a s t S (BoxSimplex.finish G (tests ps) s t l (ε/2) T L f) e ∧
      get e 44 = get x 44 ∧ ∀ j, 64+32*a ≤ j → e.mem j = x.mem j := by
  obtain ⟨m,gr,sign,g⟩ := gradient_spec (k := 18) h.ready h.edges h.vertices h.net cp.side
    h.capacities.size (by decide) (by decide)
  have hm := h.toInputs.before (g.before le_rfl) (by decide)
  have z := g.vector cp.raw (by decide)
  obtain ⟨d,net,err,k⟩ := netDiff_spec hm (by decide) (g.vector h.term (by decide))
    z ((congrFun g.regs _).trans cp.low)
  have hd := hm.before k (by decide)
  obtain ⟨u,copy,demand,c⟩ := duplicate_spec hd.ready hd.vertices err 5
  have hu := hd.before (c.before le_rfl) le_rfl
  have reg := c.regs.trans (k.regs.trans g.regs)
  have forest := ((h.forest.update g (by decide)).reserve (k.reserved 56)).update c (by decide)
  obtain ⟨e,fix,he,out,fr⟩ := correct_spec hu forest
    ((congrFun reg _).trans h.half) ((congrFun reg _).trans h.two)
    ((congrFun reg _).trans h.limit) ((congrFun reg _).trans h.double)
    (by positivity) (c.vector (k.vector z (by decide)) (by decide)) demand
  refine ⟨_,((fix.prepend copy).prepend net).prepend gr,he,
    ⟨fr.vector (c.vector (k.vector (g.vector h.term (by decide)) (by decide)) (by decide))
      le_rfl (by decide),
    fr.vector (c.vector (k.vector (g.vector cp.side (by decide)) (by decide)) (by decide))
      (by decide) (by decide),
    fr.vector (c.vector (k.vector sign (by decide)) (by decide)) (by decide) (by decide),out⟩,
    (fr.regs _ (by decide)).trans (congrFun reg _),?_⟩
  intro j hj
  exact (fr.high _ hj).trans (((c.before le_rfl).high _ hj).trans
    ((k.high _ hj).trans ((g.before le_rfl).high _ hj)))

def body : Workspace.Program := .seq loop recover

def time (G : Network V E) (ps : List (V → V)) (T L Y : ℕ) :=
  loopTime G ps T L Y + recoveryCost G (repairTime G (tests ps) T L)

def space (G : Network V E) (ps : List (V → V)) (T L Y a b : ℕ) :=
  loopSpace G ps T L Y a b + recoveryCost G (repairSpace G (tests ps) a)

theorem body_spec (h : Core G ps s t ε T L Y w a b x)
    (cp : Checkpoint G (tests ps) s t ε K 0 a l r S f x)
    (hk : 1 ≤ K) (ratio : G.Ratio L) (wide : 4*K ≤ T)
    (pos : 0 < ε) (hi : ε ≤ 1) (inv : 1/ε ≤ Y) :
    ∃ e A g, Clock.Checked w body x e (time G ps T L Y) (space G ps T L Y a b) ∧
      Inputs G (tests ps) T w a e ∧ Answer G a s t A g e ∧ get e 44 = get x 44 ∧
      (∀ j, 64+32*a ≤ j → e.mem j = x.mem j) ∧
      (G.Controls (tests ps) K → ∃ v, Separates s t A ∧ G.ApproxMax s t ε v g ∧
        G.cut A ≤ (1+ε)*v) := by
  obtain ⟨m,run,core,eq,high,lo,upper,A,g,z⟩ := loop_spec h cp hk ratio wide pos hi inv
  obtain ⟨e,fix,out,ans,regs,keep⟩ := recover_spec core z pos
  exact ⟨_,_,_,run.seq fix,out,ans,regs.trans eq,fun j hj => (keep j hj).trans (high j hj),
    fun ctrl => ⟨_,(z.claim ctrl).approx ctrl hk ratio wide pos hi inv⟩⟩

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Search
