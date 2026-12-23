import Algorithms.Graph.MaxFlow.Decision

/-! Advance the two endpoints on the RAM. The numerical bounds and
running time hold for every sampled test family. Only the quality
claim about the current cut and flow uses the approximator theorem. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Decision
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order Balance
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {s t : V} {l r ε K : ℝ}
  {T a w i : ℕ} {m : Machine} {f x : E → ℝ} {y : I × Bool → ℝ} {S : Finset V}
local notation "N" => Fintype.card V
local notation "R" => Fintype.card E
local notation "q" => ((l+r)/2)

structure Checkpoint (G : Network V E) (C : I → Finset V) (s t : V) (ε K : ℝ)
    (i a : ℕ) (l r : ℝ) (S : Finset V) (f : E → ℝ) (m : Machine) : Prop where
  low : get m 56 = .inr l
  high : get m 57 = .inr r
  side : Stored a m 17 (COO.flatten (indicator S))
  raw : Stored a m 19 (COO.flatten f)
  pos : 0 ≤ l
  le : l ≤ r
  bound : Reachable G C s t r
  claim : G.Controls C K → Window G C s t ε i l r S f

theorem Checkpoint.mid (h : Checkpoint G C s t ε K i a l r S f m) : Reachable G C s t q :=
  ⟨h.bound.ne,by linarith [h.pos,h.le],le_trans (by linarith [h.le]) h.bound.bound⟩

def step : Workspace.Program :=
  .seq assess (.branch (.test .lt ![saved 24 58,saved 24 37]) rejectStep acceptStep)

def time (G : Network V E) (C : I → Finset V) :=
  assessTime G C + (max (rejectTime (Fintype.card V)) (11+11*Fintype.card E) + 2)

theorem step_spec (h : Inputs G C T w a m) (room : 4*N+1 ≤ a)
    (term : Stored a m 16 (COO.flatten (Network.pair s t 1))) (minus : get m 43 = .inr (-1))
    (start : Checkpoint G C s t ε K i a l r S f m) (atQ : get m 59 = .inr q)
    (dual : Stored a m 20 (signedVector y)) (primal : Stored a m 21 (COO.flatten x))
    (hk : 1 ≤ K) (pos : 0 < ε) (hi : ε ≤ 1)
    (game : G.Controls C K → Saddle G C s t q x y (ε/(12*K))) :
    ∃ d, ExecWithin w step m d (time G C) ∧ Band a m d 56 58 17 ∧
      ∃ lo upper A g, Checkpoint G C s t ε K (i+1) a lo upper A g d := by
  let p := G.prices C y
  obtain ⟨o,run,fr,price,err,val⟩ := assess_spec h term atQ dual
  have core := h.band fr (by decide) (by decide)
  have amt := (fr.upper _ (by decide)).trans atQ
  have test := lt_eval (s := o) (a := saved 24 58) (b := saved 24 37)
    (x := surplus G s t q p) (y := 0) w val core.zero
  have pre := fr.relax (by decide : (56 : Workspace.Slot) ≤ 58) le_rfl
    (by decide : (17 : Page) ≤ 22)
  by_cases neg : surplus G s t q p < 0
  · have yes := test.trans (show some (decide (surplus G s t q p < 0)) = some true by simp [neg])
    obtain ⟨d,go,g,side,raw,upper⟩ := reject_spec core room
      ((fr.regs _ (by decide)).trans minus) amt price err (fr.vector start.raw (by decide))
    refine ⟨_,(run.seq (Cslib.Program.ExecWithin.branch_pos yes go)).mono ?_,
      pre.trans (g.relax (by decide) le_rfl le_rfl),l,q,(G.sweep s t p q).1,f,
      ⟨(g.regs _ (by decide)).trans ((fr.regs _ (by decide)).trans start.low),
        upper,side,raw,start.pos,by linarith [start.le],start.mid,
        fun ctrl => (start.claim ctrl).left p neg⟩⟩
    unfold time
    omega
  have no := test.trans (show some (decide (surplus G s t q p < 0)) = some false by simp [neg])
  obtain ⟨d,go,g,raw,lower⟩ := accept_spec core amt (fr.vector primal (by decide))
  refine ⟨_,(run.seq (Cslib.Program.ExecWithin.branch_neg no go)).mono ?_,
    pre.trans (g.relax le_rfl (by decide) (by decide)),q,r,S,flow G x,
    ⟨lower,(g.upper _ (by decide)).trans ((fr.regs _ (by decide)).trans start.high),
      g.vector (fr.vector start.side (by decide)) (by decide),raw,
      start.mid.nn,by linarith [start.le],start.bound,?_⟩⟩
  · unfold time
    omega
  exact fun ctrl => (start.claim ctrl).right
    (start.mid.accept ctrl hk pos hi (game ctrl) (not_lt.mp neg))

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Decision
