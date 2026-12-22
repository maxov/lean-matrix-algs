import Algorithms.Graph.FairFlow.Start

/-! From prepared sparse inputs to the cut mask and its witnessing flow. Zero volume bypasses all probes and corrections. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}
variable {u v : V} {S : Finset V} {r b : ℝ} {p : V → ℝ}

variable {δ : ℝ} {M L : ℕ}

open RAMLib.Registers RAMLib.Algebraic

def fairCore : Workspace.Program :=
  .seq start (.branch (.test .lt ![saved 24 37,saved 24 52]) (.seq series discharge) emptyAnswer)

def coreSpace (G : Network V E) (C : I → Finset V) (a : ℕ) :=
  startTime G C + max (seriesSpace G C a + dischargeSpace G C a + 1) (31+40*Fintype.card E)

variable [DecidableEq E]

theorem fairCore_spec (h : Instance G C T L M w a u v δ s) (ne : u ≠ v) (hd : 0 < δ) :
    let z := G.fairSolve C u v T L M δ
    ∃ t, Clock.Checked w fairCore s t (coreTime G C T L M) (coreSpace G C a) ∧
      Inputs G C T w a t ∧ Answer G a u v z.1 z.2 t ∧ get t 44 = get s 44 ∧
      ∀ j, 64+32*a ≤ j → t.mem j = s.mem j := by
  obtain ⟨m,init,e,k,sum⟩ := start_spec h ne
  have test := lt_eval (s := m) (a := saved 24 37) (b := saved 24 52)
    (x := 0) (y := ∑ e, G.cap e) w k.zero sum
  simp only [fairSolve]
  split
  next zero =>
    rw [zero_seed G C u v zero] at k
    obtain ⟨t,run,inputs,out,reg⟩ := emptyAnswer_spec k
    have no := test.trans (show some (decide (0 < ∑ e, G.cap e)) = some false by simp [zero.not_gt])
    exact ⟨_,(Clock.Checked.branch_neg no (Clock.Checked.of_within run)).mono
      (by omega) (by omega) |>.prepend init,inputs,out,
      (congrFun reg.regs _).trans (e.regs _ (by decide)),
      fun j le => (reg.high j le).trans (e.high j le)⟩
  next pos =>
    obtain ⟨d,games,fr,limit,double,market,res⟩ :=
      series_spec k (lt_of_not_ge pos) ((e.upper _ (by decide)).trans h.countM)
    have source := (h.forest.reserve e.toReserved).reserve fr
    obtain ⟨t,fix,inputs,out,reg⟩ := discharge_spec market res source
      (limit.trans ((e.upper _ (by decide)).trans h.limit)) double hd
    have yes := test.trans (show some (decide (0 < ∑ e, G.cap e)) = some true by simp [lt_of_not_ge pos])
    exact ⟨t,(Clock.Checked.branch_pos yes (games.seq fix)).mono
      (le_max_left _ _) (le_max_left _ _) |>.prepend init,inputs,out,
      (reg.regs _ (by decide)).trans ((fr.regs _ (by decide)).trans (e.regs _ (by decide))),
      fun j le => (reg.high j le).trans ((fr.high j le).trans (e.high j le))⟩

end GraphAlgorithms.Congestion.Network.Balance
