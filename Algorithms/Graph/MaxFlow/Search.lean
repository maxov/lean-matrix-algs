import Algorithms.Graph.MaxFlow.Validate

/-! An accelerated resident solver including preprocessing, adaptive decisions,
one final repair and a direct check of the returned primal and dual data.
Failure of the hierarchy event does not affect termination or soundness
of a positive validation bit. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Search
open MatrixAlgorithms MatrixAlgorithms.Workspace LevelOrder Decision Balance
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Network V E} {ps : List (V → V)} {s t : V} {ε K : ℝ}
  {T L Y w a b q n z B : ℕ} {x : Machine}
local notation "R" => Fintype.card E
local notation "D" => Fintype.card (Signed ps)
local notation "Z" => Fintype.card (BoxSimplex.Slot E ps)

def run (q a b z : ℕ) : Workspace.Program :=
  .seq buildSolver <| .seq (.seq start (prepare q a b z)) <|
    .seq seed (.seq body verify)

def bill (G : Network V E) (ps : List (V → V)) (B steps : ℕ) :=
  G.buildCost (tests ps) B + ((startTime G (tests ps) + prepareTime ps.length (Fintype.card E)) +
    (seedCost (Fintype.card E) + (steps + validationTime G)))

theorem run_spec (dim : G.Dimensions (tests ps) n) (depth : ps.length ≤ B+2)
    (ne : s ≠ t) (ready : Workspace.Ready w (stride n) x)
    (regs : get x = registers (stride n) (layoutArgs G (tests ps) (layers ps)
      n T L (calls L Y) s (ε/2) (1+ε)))
    (data : Resident G (tests ps) (layers ps) s t (stride n) x)
    (fit : Compact.Fit (stride n) b R D Z) (size : 64 < stride n)
    (past : 64+32*stride n ≤ q) (room : q+64 < 2^w)
    (bank : OutputsSlice x.mem q (child (stride n) b R D Z T L Y))
    (hk : 1 ≤ K) (ratio : G.Ratio L) (wide : 4*K ≤ T)
    (pos : 0 < ε) (hi : ε ≤ 1) (inv : 1/ε ≤ Y) :
    ∃ e S f, Clock.Checked w (run q (stride n) b Z) x e
      (bill G ps B (time G ps T L Y)) (bill G ps B (space G ps T L Y (stride n) b)) ∧
      Inputs G (tests ps) T w (stride n) e ∧ Answer G (stride n) s t S f e ∧
      get e 59 = .inr (if valid G s t ε S f then 1 else 0) ∧
      (∀ j, 64+32*stride n ≤ j → e.mem j = x.mem j) ∧
      (G.Controls (tests ps) K → valid G s t ε S f = true) := by
  obtain ⟨d,build,initial,factor,keep,owners,k⟩ := buildSolver_spec (B := B) dim
    (by rw [Fintype.card_fin]; exact depth) ne ready regs data
  obtain ⟨m,prep,core,mask,eq,h⟩ := prepare_spec initial (keep.trans regs) owners ne fit size
    past room (RAMLib.Algebraic.Record.keepSlice bank (fun j lo _ => k _ (past.trans lo)))
  obtain ⟨r,init,base,cp,c,fr⟩ := seed_spec core ne pos mask K
  obtain ⟨u,S,f,search,steady,ans,c',fr',good⟩ := body_spec base cp hk ratio wide pos hi inv
  obtain ⟨e,check,g,bit⟩ := verify_spec steady ans (c'.trans (c.trans (eq.trans factor)))
  refine ⟨_,_,_,(((search.appendWithin check).prepend init).prepend prep).prepend build,
    steady.band g (by decide) (by decide),ans.keep g,bit,
    fun j hj => (g.high j hj).trans ((fr' j hj).trans
      ((fr j hj).trans ((h j hj).trans (k j hj)))),?_⟩
  intro ctrl
  obtain ⟨v,sep,correct,cut⟩ := good ctrl
  exact valid_of_approx G s t ε S f pos sep correct cut

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Search
