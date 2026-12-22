import Algorithms.Matrix.Workspace.Allocate
import Algorithms.Matrix.Workspace.Affine
import Algorithms.Matrix.Workspace.Linear
import Algorithms.Graph.FairFlow.Pass

/-! Persistent state for the probe on a fixed cut. The terminal vector, mask, oriented crossing indicators and swing weights occupy pages 16 to 19. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}
variable {u v : V} {S : Finset V} {r b : ℝ} {p : V → ℝ}

def indicator (S : Finset V) (i : V) : ℝ := if i ∈ S then 1 else 0

structure Request (G : Network V E) (C : I → Finset V) (T w a : ℕ)
    (u v : V) (S : Finset V) (r b : ℝ) (s : Machine) : Prop extends Inputs G C T w a s where
  half : get s 41 = .inr (1/2)
  two : get s 42 = .inr 2
  minus : get s 43 = .inr (-1)
  rateR : get s 47 = .inr r
  budget : get s 48 = .inr b
  minusTwo : get s 49 = .inr (-2)
  pairAt : Stored a s 16 (COO.flatten (Network.pair u v 1))
  cutAt : Stored a s 17 (COO.flatten (indicator S))
  size : 4*Fintype.card E+1 ≤ a
  roomV : 4*Fintype.card V+1 ≤ a

theorem Request.keep {j : Page} {l k : Slot} (h : Request G C T w a u v S r b s)
    (e : Band a s t l k j) (lo : 50 ≤ l) (le : 18 ≤ j) :
    Request G C T w a u v S r b t := by
  have z := e.relax lo le_rfl le
  exact ⟨h.toInputs.band z (by decide) (by decide),
    (z.regs _ (by decide)).trans h.half,(z.regs _ (by decide)).trans h.two,
    (z.regs _ (by decide)).trans h.minus,(z.regs _ (by decide)).trans h.rateR,
    (z.regs _ (by decide)).trans h.budget,(z.regs _ (by decide)).trans h.minusTwo,
    z.vector h.pairAt (by decide),z.vector h.cutAt (by decide),h.size,h.roomV⟩

structure Market (G : Network V E) (C : I → Finset V) (T w a : ℕ)
    (u v : V) (S : Finset V) (r b : ℝ) (s : Machine) : Prop
    extends Request G C T w a u v S r b s where
  crossAt : Stored a s 18 (COO.flatten (G.cross S))
  swingAt : Stored a s 19 (COO.flatten (G.swing S r))
  due : get s 50 = .inr (r*G.cut S-b)

theorem Market.keep {j : Page} {l k : Slot} (h : Market G C T w a u v S r b s)
    (e : Band a s t l k j) (lo : 51 ≤ l) (le : 20 ≤ j) :
    Market G C T w a u v S r b t := by
  have z := e.relax lo le_rfl le
  exact ⟨h.toRequest.keep z (by decide) (by decide),z.vector h.crossAt (by decide),
    z.vector h.swingAt (by decide),(z.regs _ (by decide)).trans h.due⟩

theorem Market.write {j : Page} (h : Market G C T w a u v S r b s) (e : Changed a s t j)
    (le : 20 ≤ j) : Market G C T w a u v S r b t :=
  h.keep ((e.before le).band 51 63) le_rfl le_rfl

def propose : Workspace.Program :=
  .seq (zip 35 43 37 24 18 25 scaledProduct) (Workspace.allocate 35 48 37 25 19 26)

def offerTime (_G : Network V E) :=
  (10+Fintype.card E*(2+9))+allocationTime (Fintype.card E)

theorem propose_spec (h : Market G C T w a u v S r b s) (hr : 0 ≤ r) (hb : 0 < b)
    (grad : Stored a s 24 (COO.flatten (G.gradient p))) :
    let z := G.offer S r p b
    ∃ t, ExecWithin w propose s t (offerTime G) ∧ Band a s t 56 58 25 ∧
      get t 56 = .inr z.price ∧ Stored a t 26 (COO.flatten z.take) := by
  classical
  intro z
  have nn (e : E) : 0 ≤ G.swing S r e := mul_nonneg (by positivity)
    (mul_nonneg (abs_nonneg _) (G.nonneg _))
  let keys := COO.flatten (fun i => -G.priority S p i)
  obtain ⟨t,run,neg,fr⟩ := zip_spec (k := 25) (v := keys) (scaledProduct_spec (-1) _)
    h.ready h.edges grad h.crossAt h.minus h.zero (by funext; simp [keys,COO.flatten,priority])
  have m := h.write fr (by decide)
  have book : Book w a 35 48 37 25 19 26 keys (COO.flatten (G.swing S r)) b t :=
    ⟨m.ready,m.edges,m.budget,m.zero,neg,m.swingAt,by decide,by decide,by decide⟩
  obtain ⟨price,bound,eq⟩ := allocation (G.priority S p) (G.swing S r) nn hb
  rw [← price] at bound
  obtain ⟨d,ex,_,out,vec,e⟩ := Workspace.allocate_spec book hb (fun _ => nn _) h.size bound
  rw [eq] at vec
  exact ⟨d,run.seq ex,((fr.before le_rfl).band _ _).trans (e.relax le_rfl le_rfl (by decide)),
    out.trans (congrArg Sum.inr price),vec⟩

end GraphAlgorithms.Congestion.Network.Balance
