import Algorithms.Graph.FairFlow.Correction

/-! Discharge the measured imbalance with the verified forest correction. Pages 16 to 19 hold the terminals, cut, crossing signs and saved flow throughout the solve. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}
variable {u v : V} {S : Finset V} {r b : ℝ} {p : V → ℝ}

variable {δ : ℝ} {M L : ℕ}

variable [DecidableEq E]

def discharge : Workspace.Program :=
  .seq finalDemand <| .seq scales (.seq repair normalizeFlow)

def dischargeSpace (G : Network V E) (C : I → Finset V) (a : ℕ) :=
  demandTime G+(4+(repairSpace G C a+(13+11*Fintype.card E)))

structure Answer (G : Network V E) (a : ℕ) (u v : V) (S : Finset V) (f : E → ℝ)
    (s : Machine) : Prop where
  pairAt : Stored a s 16 (COO.flatten (Network.pair u v 1))
  cutAt : Stored a s 17 (COO.flatten (indicator S))
  crossAt : Stored a s 18 (COO.flatten (G.cross S))
  flow : Stored a s 19 (COO.flatten f)

theorem discharge_spec {reply : Finset V ⊕ (E → ℝ)}
    (h : Market G C T w a u v S r b s) (res : outcome a s reply)
    (forest : ForestScan.Source G a s) (limit : get s 61 = .inr (L : ℝ))
    (double : get s 51 = .inr (2*δ)) (hd : 0 < δ) :
    let f := reply.elim (fun _ => 0) id
    let g := G.repairFlow C T L (G.imbalance u v S f) (δ/3)
    ∃ t, Clock.Checked w discharge s t (dischargeTime G C T L) (dischargeSpace G C a) ∧
      Inputs G C T w a t ∧ Answer G a u v S (corrected f g δ) t ∧ PageRange a s t 51 16 19 := by
  intro f g
  obtain ⟨m,init,hm,flow,err,e,prev⟩ := finalDemand_spec h res
  obtain ⟨o,start,ho,scale,inv,mem,regs⟩ := scales_spec hm
    ((e.regs _ (by decide)).trans double) ((e.regs _ (by decide)).trans h.two) hd
  have reg (j : Slot) (ne : j ≠ 56) (lt : j < 55) : get o j = get s j :=
    (regs j ne (ne_of_lt (lt.trans (by decide)))).trans (e.regs _ lt)
  have saved (i : ℕ) (lo : base a 9 ≤ i) (hi : i < base a 19) : o.mem i = s.mem i :=
    (congrFun mem _).trans (prev.mem _ lo hi)
  have k : Factors G a L (δ/3) o :=
    ⟨(reg _ (by decide) (by decide)).trans h.half,(reg _ (by decide) (by decide)).trans h.two,
      scale,(regs _ (by decide) (by decide)).trans ((e.upper _ (by decide)).trans limit),
      forest.raw.keep (fun j lo lt => saved j lo (lt.trans_le (base_mono _ (by decide)))),
      (reg _ (by decide) (by decide)).trans forest.limit,(reg _ (by decide) (by decide)).trans forest.top⟩
  have source : Stored a o 5 (COO.flatten (G.imbalance u v S f)) :=
    ⟨err.size,fun j => (congrFun mem _).trans (err.data j)⟩
  obtain ⟨x,fix,hx,corr,l⟩ := repair_spec ho k inv source
  have raw : Stored a o 19 (COO.flatten f) :=
    ⟨flow.size,fun j => (congrFun mem _).trans (flow.data j)⟩
  obtain ⟨t,run,fr,out⟩ := normalizeFlow_spec hx
    ((l.regs _ (by decide)).trans ((reg _ (by decide) (by decide)).trans double))
    ((l.regs _ (by decide)).trans k.half) hd (l.vector raw (by decide) (by decide)) corr
  have protect : PageRange a s t 51 16 19 := by
    refine ⟨fun j lt => (fr.regs _ lt).trans
      ((l.regs _ (lt.trans (by decide))).trans (reg _ (ne_of_lt (lt.trans (by decide))) (lt.trans (by decide)))),?_,?_⟩
    · intro i lo hi
      exact (fr.mem _ hi).trans ((l.mem _ lo (hi.trans_le (base_mono _ (by decide)))).trans
        (saved _ ((base_mono _ (by decide)).trans lo) hi))
    intro j le
    exact (fr.high j le).trans ((l.high j le).trans ((congrFun mem j).trans (e.high j le)))
  exact ⟨t,((fix.appendWithin run).prepend start.within).prepend init,
    hx.band fr (by decide) (by decide),⟨protect.vector h.pairAt le_rfl (by decide),
      protect.vector h.cutAt (by decide) (by decide),protect.vector h.crossAt (by decide) (by decide),out⟩,
    protect⟩

end GraphAlgorithms.Congestion.Network.Balance
