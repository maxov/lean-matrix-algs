import Algorithms.Graph.FairFlow.Choose
import Algorithms.Graph.FairFlow.Discharge

/-! Prepare the first stage from the two sparse systems, test costs and the terminal vector. Preserve the forest until correction. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}
variable {u v : V} {S : Finset V} {r b : ℝ} {p : V → ℝ}

variable {δ : ℝ} {M L : ℕ}

structure Instance (G : Network V E) (C : I → Finset V) (T L M w a : ℕ) (u v : V) (δ : ℝ)
    (s : Machine) : Prop extends Inputs G C T w a s where
  half : get s 41 = .inr (1/2)
  twice : get s 42 = .inr 2
  minus : get s 43 = .inr (-1)
  minusTwo : get s 49 = .inr (-2)
  dec : get s 51 = .inr (2*δ)
  quarter : get s 53 = .inr (1/4)
  ratio : get s 54 = .inr (3/4)
  limit : get s 61 = .inr (L : ℝ)
  countM : get s 62 = .inr (M : ℝ)
  options : get s 63 = .inl (Fintype.card (Option I))
  table : Packed a s 5 (triples (seedTable C u))
  costs : Stored a s 0 (G.seedCosts C u)
  terminals : Stored a s 16 (COO.flatten (Network.pair u v 1))
  forest : ForestScan.Source G a s

def start : Workspace.Program := .seq (total 35 4 52) seedCut

theorem start_spec (h : Instance G C T L M w a u v δ s) (ne : u ≠ v) :
    ∃ t, ExecWithin w start s t (startTime G C) ∧ Band a s t 52 55 17 ∧
      Stage G C T w a u v (G.seed C u v Finset.univ.toList) δ 0 t ∧ get t 52 = .inr (∑ e, G.cap e) := by
  obtain ⟨m,read,regs,mem⟩ := total_spec h.ready h.edges h.capacities 52
  rw [COO.sum_flatten] at read
  have e := ((unchanged (a := a) regs mem 17).band 52 52).set le_rfl le_rfl (∑ e, G.cap e)
  have k : Candidates G C T w a u v (put m 52 (∑ e, G.cap e)) :=
    ⟨h.toInputs.band e (by decide) (by decide),(e.upper _ (by decide)).trans h.options,get_put ..,
      e.packed h.table (by decide),e.vector h.costs (by decide),
      e.vector h.terminals (by decide)⟩
  obtain ⟨t,run,l,mask⟩ := seedCut_spec k ne
  have fr := (e.relax le_rfl (by decide) le_rfl).trans (l.relax (by decide) le_rfl le_rfl)
  have sum := (l.regs _ (by decide)).trans k.volume
  have := h.forest.raw.vertices
  have := h.forest.raw.edges
  exact ⟨_,(read.seq run).mono (by unfold startTime; omega),fr,
    ⟨h.toInputs.band fr (by decide) (by decide),(fr.regs _ (by decide)).trans h.half,
      (fr.regs _ (by decide)).trans h.twice,(fr.regs _ (by decide)).trans h.minus,
      (fr.regs _ (by decide)).trans h.minusTwo,(fr.regs _ (by decide)).trans h.dec,
      by simpa [allowance] using sum,
      (l.regs _ (by decide)).trans ((e.upper _ (by decide)).trans h.quarter),
      (l.regs _ (by decide)).trans ((e.upper _ (by decide)).trans h.ratio),
      fr.vector h.terminals (by decide),mask,by omega,by omega⟩,sum⟩

def emptyAnswer : Workspace.Program :=
  .seq (applyOp 35 34 2 17 18 Edges.incidence.code) (fill 35 37 19)

theorem emptyAnswer_spec (h : Stage G C T w a u v {u} δ 0 s) :
    ∃ t, ExecWithin w emptyAnswer s t (29+40*Fintype.card E) ∧
      Inputs G C T w a t ∧ Answer G a u v {u} 0 t ∧ get t 44 = get s 44 := by
  obtain ⟨m,prod,sign,e⟩ := gradient_spec (k := 18)
    h.ready h.edges h.vertices h.net h.cutAt h.capacities.size (by decide) (by decide)
  have k := h.toInputs.before (e.before le_rfl) (by decide)
  obtain ⟨t,pass,flow,l⟩ := fill_spec k.ready k.edges k.zero k.capacities.size 19
  have fr := (e.before le_rfl).thenWrite l (by decide)
  refine ⟨_,(prod.seq pass).mono ?_,h.toInputs.before fr (by decide),
    ⟨fr.vector h.pairAt (by decide),fr.vector h.cutAt (by decide),
      l.vector sign (by decide),flow⟩,congrFun fr.regs _⟩
  omega

end GraphAlgorithms.Congestion.Network.Balance
