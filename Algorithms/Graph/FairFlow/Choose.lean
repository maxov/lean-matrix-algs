import Algorithms.Graph.FairFlow.Theory.SolverCost
import Algorithms.Graph.FairFlow.Theory.SeedTable
import Algorithms.Matrix.Workspace.Argmin
import Algorithms.Graph.FairFlow.Stage

/-! Select the cheapest separating test, breaking ties in the order of the recursive seed algorithm. The singleton is also a candidate. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}
variable {u v : V} {S : Finset V} {r b : ℝ} {p : V → ℝ}

variable {δ : ℝ} {M L : ℕ}

structure Candidates (G : Network V E) (C : I → Finset V) (T w a : ℕ)
    (u v : V) (s : Machine) : Prop extends Inputs G C T w a s where
  options : get s 63 = .inl (Fintype.card (Option I))
  volume : get s 52 = .inr (∑ e, G.cap e)
  table : Packed a s 5 (triples (seedTable C u))
  costs : Stored a s 0 (G.seedCosts C u)
  terminals : Stored a s 16 (COO.flatten (Network.pair u v 1))

theorem Candidates.keep (h : Candidates G C T w a u v s) (e : Band a s t 55 55 17) :
    Candidates G C T w a u v t :=
  ⟨h.toInputs.band e (by decide) (by decide),(e.upper _ (by decide)).trans h.options,
    (e.regs _ (by decide)).trans h.volume,e.packed h.table (by decide),
    e.vector h.costs (by decide),e.vector h.terminals (by decide)⟩

def choose : Workspace.Program :=
  .seq (applyOp 63 34 5 16 17 Operator.sparse) <| .seq (addTo 55 52 38) <|
  .seq (zip 63 55 37 0 17 18 replaceOnZero) (minMask 63 37 38 18 18)

def chooseTime (C : I → Finset V) := 94+28*Fintype.card I+16*testEntries C

theorem choose_spec (h : Candidates G C T w a u v s) :
    ∃ t, ExecWithin w choose s t (chooseTime C) ∧ Band a s t 55 55 17 ∧
      Stored a t 17 (signs C u v) ∧ Stored a t 18 (spike (G.firstRow C u v)) := by
  obtain ⟨m,run,out,e⟩ := sparse_spec (k := 17) (A := seedTable C u)
    h.ready h.options h.vertices h.table h.terminals h.costs.size (by decide) (by decide)
    (seed_signs C u v)
  let c := (∑ e, G.cap e)+1
  have add := addTo_spec w 55 ((congrFun e.regs _).trans h.volume)
    ((congrFun e.regs _).trans h.one)
  have l := ((e.before le_rfl).band 55 55).set le_rfl le_rfl c
  have k := h.keep l
  obtain ⟨z,pass,scores,p⟩ := zip_spec (k := 18) (replaceOnZero_spec c)
    k.ready k.options k.costs (out.put_field _ _) (get_put ..) k.zero (G.seed_grades C u v)
  have f := l.write p (by decide)
  have g := h.keep f
  obtain ⟨t,scan,mask,o⟩ := minMask_spec g.ready g.options g.zero g.one scores options_pos 18
  refine ⟨t,(run.seq (add.within.seq (pass.seq scan))).mono ?_,f.write o (by decide),
    o.vector (p.vector (out.put_field _ _) (by decide)) (by decide),mask⟩
  rw [chooseTime,seed_size,Fintype.card_option]
  omega

def seedCut : Workspace.Program :=
  .seq choose <| .seq (inner 63 17 18 55) <|
    .seq (applyOp 34 63 5 18 19 Operator.adjointCode) (zip 34 55 37 19 19 17 complementIfNegative)

theorem seedCut_spec (h : Candidates G C T w a u v s) (ne : u ≠ v) :
    ∃ t, ExecWithin w seedCut s t (seedTime C) ∧ Band a s t 55 55 17 ∧
      Stored a t 17 (COO.flatten (indicator (G.seed C u v Finset.univ.toList))) := by
  obtain ⟨m,run,e,sign,mask⟩ := choose_spec h
  have g := h.keep e
  obtain ⟨z,read,regs,mem⟩ := inner_spec g.ready g.options sign mask 55
  rw [COO.dot_spike] at read
  let j := G.firstRow C u v
  have l := ((unchanged (a := a) regs mem 19).band 55 55).set le_rfl le_rfl (signs C u v j)
  have prev := e.trans (l.relax le_rfl le_rfl (by decide))
  have k := h.keep prev
  have eq := seed_extract C u j
  obtain ⟨d,prod,cut,o⟩ := adjoint_spec (k := 19) (A := (seedTable C u))
    k.ready k.vertices k.options k.table (l.vector mask (by decide)) k.vsize
    (by decide) (by decide) eq
  have f := prev.write o (by decide)
  have m' := h.keep f
  obtain ⟨t,pass,out,r⟩ := zip_spec (k := 17)
    (v := COO.flatten (indicator (G.seed C u v Finset.univ.toList)))
    (complementIfNegative_spec (signs C u v j)) m'.ready m'.vertices cut cut
    ((congrFun o.regs _).trans (get_put ..)) m'.zero (by
      funext i; exact G.seed_orient C u v ne ((Fintype.equivFin V).symm i))
  refine ⟨t,(run.seq (read.seq (prod.seq pass))).mono ?_,f.write r le_rfl,out⟩
  rw [seedTime,chooseTime,seed_size,Fintype.card_option]
  omega

end GraphAlgorithms.Congestion.Network.Balance
