import Algorithms.Graph.MaxFlow.PrepareGame

/-! Compute the high endpoint by summing capacities on the seed cut.
The zero flow and zero low endpoint work even for disconnected graphs. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Search
open MatrixAlgorithms MatrixAlgorithms.Workspace LevelOrder Decision Balance
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib
variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype I]
  {G : Network V E} {ps : List (V → V)} {C : I → Finset V} {s t : V} {ε K : ℝ}
  {T L Y w a b : ℕ} {x : Machine} {S : Finset V}
local notation "R" => Fintype.card E

def capacity (p : Workspace.Slot) : Workspace.Program :=
  reducePairs 35 37 37 4 18 replaceOnZero p

theorem capacity_spec (h : Inputs G C T w a x)
    (cross : Stored a x 18 (COO.flatten (G.cross S))) (p : Workspace.Slot) :
    ∃ y, ExecWithin w (capacity p) x y (11+10*R) ∧
      Band a x y p p 20 ∧ get y p = .inr (G.cut S) := by
  obtain ⟨m,read,reg,mem⟩ := reducePairs_spec (replaceOnZero_spec 0)
    h.ready h.edges h.capacities cross h.zero h.zero p
  have value : (∑ i, if COO.flatten (G.cross S) i = 0 then 0 else COO.flatten G.cap i) = G.cut S := by
    refine Eq.trans ?_ (COO.sum_flatten (fun e => |G.cross S e| * G.cap e))
    apply Finset.sum_congr rfl
    intro i _
    unfold COO.flatten
    rcases G.cross_cases S ((Fintype.equivFin E).symm i) with eq|eq|eq <;> norm_num [eq]
  rw [value] at read
  exact ⟨_,read.mono (by omega),
    ((unchanged reg mem 20).band p p).set le_rfl le_rfl _,get_put ..⟩

def seed : Workspace.Program :=
  .seq (applyOp 35 34 2 17 18 Edges.incidence.code) <| .seq (fill 35 37 19) <|
    .seq (capacity 57) (moveTo 56 37)

def seedCost (r : ℕ) := 41+28*r

theorem seed_spec (h : Core G ps s t ε T L Y w a b x)
    (ne : s ≠ t) (pos : 0 < ε)
    (cut : Stored a x 17 (COO.flatten (indicator (G.seed (tests ps) s t Finset.univ.toList))))
    (K : ℝ) :
    let S := G.seed (tests ps) s t Finset.univ.toList
    ∃ d, ExecWithin w seed x d (seedCost R) ∧ Core G ps s t ε T L Y w a b d ∧
      Checkpoint G (tests ps) s t ε K 0 a 0 (G.cut S) S 0 d ∧ get d 44 = get x 44 ∧
      ∀ j, 64+32*a ≤ j → d.mem j = x.mem j := by
  intro S
  obtain ⟨m,go,sign,g⟩ := gradient_spec (k := 18) h.ready h.edges h.vertices h.net cut
    h.capacities.size (by decide) (by decide)
  have hm := h.toInputs.before (g.before le_rfl) (by decide)
  obtain ⟨d,clear,empty,f⟩ := fill_spec hm.ready hm.edges hm.zero h.capacities.size 19
  have hd := hm.before (f.before le_rfl) (by decide)
  obtain ⟨z,read,cap,c⟩ := capacity_spec hd (f.vector sign (by decide)) 57
  have low := moveTo_spec w 56 ((cap.regs _ (by decide)).trans hd.zero)
  have k := (cap.relax (by decide : (56 : Workspace.Slot) ≤ 57) le_rfl le_rfl).set
    le_rfl (by decide) 0
  have fr := (((g.before le_rfl).thenWrite f (by decide)).band 56 57).trans
    (k.relax le_rfl le_rfl (by decide))
  have init := Window.start ne pos G (tests ps)
  exact ⟨_,(go.seq (clear.seq (read.seq low.within))).mono (by unfold seedCost; omega),
    h.band (fr.relax le_rfl (by decide) (by decide)),⟨get_put ..,
      (get_other _ _ (by decide)).trans c,fr.vector cut (by decide),k.vector empty (by decide),
      le_rfl,G.cut_nonneg _,init.valid,fun _ => init⟩,fr.regs _ (by decide),fr.high⟩

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Search
