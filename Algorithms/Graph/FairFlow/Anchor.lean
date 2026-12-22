import Algorithms.Graph.FairFlow.Market

/-! Anchor a price vector by its terminal difference and compute the signed edge gradients. Keep the anchored prices available for a possible dual sweep. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}
variable {u v : V} {S : Finset V} {r b : ℝ} {p : V → ℝ}

def anchor : Workspace.Program :=
  .seq (inner 34 22 16 55) (zip 34 55 37 22 17 22 subtractMultiple)

def anchorTime (_G : Network V E) :=
  (4+(1+(1+(Fintype.card V*9+2)))+1)+(10+Fintype.card V*(2+9))

theorem anchor_spec (h : Market G C T w a u v S r b s)
    (price : Stored a s 22 (COO.flatten p)) :
    ∃ t, ExecWithin w anchor s t (anchorTime G) ∧ Band a s t 55 55 22 ∧
      Stored a t 22 (COO.flatten (anchored u v S p)) := by
  obtain ⟨z,read,regs,mem⟩ := inner_spec h.ready h.vertices price h.pairAt 55
  rw [COO.dot_flatten,pair_price,mul_one] at read
  have e := ((unchanged (a := a) regs mem 23).band 55 55).set le_rfl le_rfl (p u-p v)
  have g := h.keep e (by decide) (by decide)
  obtain ⟨t,run,out,fr⟩ := zip_spec (k := 22) (v := COO.flatten (anchored u v S p))
    (subtractMultiple_spec (p u-p v) _) g.ready g.vertices (e.vector price (by decide))
    g.cutAt (get_put ..) g.zero (by
      funext i
      simp [COO.flatten,indicator,anchored,mul_ite])
  exact ⟨t,read.seq run,(e.relax le_rfl le_rfl (by decide)).write fr le_rfl,out⟩

def pricesAndGradient : Workspace.Program :=
  .seq (applyOp 34 36 3 20 22 Operator.adjointCode) <|
    .seq anchor (applyOp 35 34 2 22 24 Edges.incidence.code)

def pricesTime (_G : Network V E) (C : I → Finset V) :=
  63+24*Fintype.card V+36*Fintype.card E+32*testEntries C

theorem pricesAndGradient_spec (h : Market G C T w a u v S r b s)
    (wt : Stored a s 20 (COO.flatten y)) :
    let p := anchored u v S (G.prices C y)
    ∃ t, ExecWithin w pricesAndGradient s t (pricesTime G C) ∧ Band a s t 55 55 22 ∧
      Stored a t 22 (COO.flatten p) ∧ Stored a t 24 (COO.flatten (G.gradient p)) := by
  intro p
  have price := G.balance_prices C y
  obtain ⟨z,run,out,first⟩ := adjoint_spec (k := 22) (A := (G.balanceTable C))
    h.ready h.vertices h.tests h.testsAt wt h.vsize (by decide) (by decide) price
  obtain ⟨d,pass,fr,anch⟩ := anchor_spec (h.write first (by decide)) out
  have prev := ((first.before le_rfl).band _ _).trans fr
  have g := h.keep prev (by decide) (by decide)
  obtain ⟨t,prod,value,last⟩ := gradient_spec (k := 24)
    g.ready g.edges g.vertices g.net anch h.capacities.size (by decide) (by decide)
  refine ⟨t,(run.seq (pass.seq prod)).mono ?_,prev.write last (by decide),
    last.vector anch (by decide),value⟩
  rw [pricesTime,anchorTime,balance_size]
  omega

end GraphAlgorithms.Congestion.Network.Balance
