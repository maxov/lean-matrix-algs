import Algorithms.Graph.FairFlow.Anchor

/-! Form the flow on internal edges and crossing edges separately. The two supports are disjoint, including when an edge is a loop. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}
variable {u v : V} {S : Finset V} {r b : ℝ} {p : V → ℝ}

variable {x : E → ℝ}

def internal (G : Network V E) (S : Finset V) (p : V → ℝ) :=
  fun e => if G.cross S e = 0 then -(G.downhill p e) else 0

def across (G : Network V E) (S : Finset V) (r : ℝ) (x : E → ℝ) :=
  fun e => G.cross S e * (r*G.cap e) * (1+ -2*x e)

omit [Fintype V] [Fintype E] in
theorem trade_eq : G.trade S r p x = internal G S p + across G S r x := by
  funext e
  by_cases z : G.cross S e = 0 <;> simp [trade,internal,across,z,sub_eq_add_neg]

def withinFlow : Workspace.Program :=
  .seq (zip 35 43 37 4 18 23 scaleUnmarked) (zip 35 37 37 23 24 23 flipBelow)

theorem withinFlow_spec (h : Market G C T w a u v S r b s)
    (grad : Stored a s 24 (COO.flatten (G.gradient p))) :
    ∃ t, ExecWithin w withinFlow s t (20+25*Fintype.card E) ∧
      Stored a t 23 (COO.flatten (internal G S p)) ∧ Changed a s t 23 := by
  obtain ⟨z,run,neg,fr⟩ := zip_spec (k := 23) (scaleUnmarked_spec (-1)) h.ready h.edges h.capacities
    h.crossAt h.minus h.zero rfl
  have g := h.write fr (by decide)
  obtain ⟨t,ex,out,e⟩ := zip_spec (k := 23) (v := COO.flatten (internal G S p)) (flipBelow_spec 0 _)
    g.ready g.edges neg (fr.vector grad (by decide)) g.zero g.zero (by
      funext i
      simp only [COO.flatten,internal,downhill]
      split_ifs <;> ring)
  exact ⟨t,(run.seq ex).mono (by omega),out,fr.trans e⟩

def crossFlow : Workspace.Program :=
  .seq (zip 35 47 37 4 18 27 scaledProduct) (zip 35 49 38 27 26 27 multiplyGain)

theorem crossFlow_spec (h : Market G C T w a u v S r b s)
    (take : Stored a s 26 (COO.flatten x)) :
    ∃ t, ExecWithin w crossFlow s t (20+23*Fintype.card E) ∧
      Stored a t 27 (COO.flatten (across G S r x)) ∧ Changed a s t 27 := by
  obtain ⟨z,run,scale,fr⟩ := zip_spec (k := 27) (scaledProduct_spec r _) h.ready h.edges
    h.capacities h.crossAt h.rateR h.zero rfl
  have g := h.write fr (by decide)
  obtain ⟨t,ex,out,e⟩ := zip_spec (k := 27) (v := COO.flatten (across G S r x))
    (multiplyGain_spec (-2)) g.ready g.edges scale (fr.vector take (by decide)) g.minusTwo g.one rfl
  exact ⟨t,(run.seq ex).mono (by omega),out,fr.trans e⟩

def tradeFlow : Workspace.Program :=
  .seq withinFlow <| .seq crossFlow (addScaled 35 38 23 27)

theorem tradeFlow_spec (h : Market G C T w a u v S r b s)
    (grad : Stored a s 24 (COO.flatten (G.gradient p))) (take : Stored a s 26 (COO.flatten x)) :
    ∃ t, ExecWithin w tradeFlow s t (48+59*Fintype.card E) ∧ Before a s t 23 ∧
      Stored a t 23 (COO.flatten (G.trade S r p x)) ∧ Stored a t 24 (COO.flatten (G.gradient p)) := by
  obtain ⟨z,run,inside,fr⟩ := withinFlow_spec h grad
  have g := h.write fr (by decide)
  obtain ⟨d,ex,cross,e⟩ := crossFlow_spec g (fr.vector take (by decide))
  have j := g.write e (by decide)
  obtain ⟨t,last,out,w⟩ := addScaled_spec j.ready j.edges j.one (e.vector inside (by decide)) cross
  rw [one_smul] at out
  rw [trade_eq]
  exact ⟨t,(run.seq (ex.seq last)).mono (by omega),
    ((fr.before le_rfl).thenWrite e (by decide)).thenWrite w le_rfl,out,
    w.vector (e.vector (fr.vector grad (by decide)) (by decide)) (by decide)⟩

end GraphAlgorithms.Congestion.Network.Balance
