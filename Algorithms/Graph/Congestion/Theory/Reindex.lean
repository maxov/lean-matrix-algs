import Algorithms.Graph.Congestion.Theory.Build
import Algorithms.Graph.Congestion.Theory.Estimate
import Algorithms.Graph.Congestion.Theory.Indexed

/-! Renumber edges without changing the vertex set. Routing, test
quality and fairness are independent of the chosen numbering. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms
variable {V E D : Type} (G : Network V E) (e : D ≃ E)

def reindex : Network V D where
  src := G.src ∘ e
  dst := G.dst ∘ e
  cap := G.cap ∘ e
  nonneg i := G.nonneg (e i)

variable [Fintype D] [Fintype E]

theorem reindex_sum : ∑ i, (G.reindex e).cap i = ∑ i, G.cap i := e.sum_comp G.cap

variable [DecidableEq V]

theorem reindex_cut (S : Finset V) : (G.reindex e).cut S = G.cut S :=
  e.sum_comp (fun i => |G.cross S i| * G.cap i)

theorem reindex_net (f : D → ℝ) : (G.reindex e).net f = G.net (f ∘ e.symm) := by
  funext v
  rw [net,net,← e.sum_comp]
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  rfl

variable {G} {a : ℝ} {u v : V} {S : Finset V} {f : D → ℝ} {b : ℕ}

omit [Fintype D] [Fintype E] [DecidableEq V] in
theorem reindex_bounded : (G.reindex e).Bounded f a ↔ G.Bounded (f ∘ e.symm) a := by
  unfold Bounded
  rw [← e.forall_congr_right]
  simp [reindex]

theorem reindex_fair : (G.reindex e).Fair u v a S f ↔ G.Fair u v a S (f ∘ e.symm) := by
  have across :
      (∀ i, |(G.reindex e).cross S i| * (G.reindex e).cap i ≤ a*((G.reindex e).cross S i * f i)) ↔
      (∀ i, |G.cross S i| * G.cap i ≤ a*(G.cross S i * (f ∘ e.symm) i)) := by
    rw [← e.forall_congr_right]
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    rfl
  constructor
  · intro h
    exact ⟨h.sep,(reindex_bounded e).mp h.feasible,by rw [← reindex_net]; exact h.conserves,
      across.mp h.across⟩
  intro h
  exact ⟨h.sep,(reindex_bounded e).mpr h.feasible,by rw [reindex_net]; exact h.conserves,
    across.mpr h.across⟩

theorem reindex_routes (d : V → ℝ) :
    (G.reindex e).Routes d a ↔ G.Routes d a := by
  constructor
  · rintro ⟨f,h,bd⟩
    exact ⟨f ∘ e.symm,(G.reindex_net e f).symm.trans h,(reindex_bounded e).mp bd⟩
  rintro ⟨f,h,bd⟩
  refine ⟨f ∘ e,?_,fun i => bd (e i)⟩
  rw [reindex_net,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,h]

variable [Fintype V] {ps : List (V → V)}

theorem reindex_approximates : (G.reindex e).Approximates ps a ↔ G.Approximates ps a := by
  have below (d : V → ℝ) (r : ℝ) : (G.reindex e).Below ps d r = G.Below ps d r := by
    simp only [Below,reindex_cut]
  constructor <;> intro h <;> constructor
  · intros d r hr; rw [← below]; exact h.lower d r ((reindex_routes e _).mpr hr)
  · intros d r hr hd; rw [← reindex_routes e]; exact h.upper d r hr (by rwa [below])
  · intros d r hr; rw [below]; exact h.lower d r ((reindex_routes e _).mp hr)
  · intros d r hr hd; rw [reindex_routes]; exact h.upper d r hr (by rwa [below] at hd)

omit [DecidableEq V] in
theorem Input.reindex (h : G.Input b) : (G.reindex e).Input b :=
  ⟨h.pos,fun i => h.unit (e i),h.size,by rw [reindex_sum]; exact h.vol⟩

variable (G) (o : Fin (Fintype.card E) ≃ E)

/-- Relabel edges so that the usual array representation reads them in order o. -/
def orderPerm : Equiv.Perm E := (Fintype.equivFin E).trans o

omit [DecidableEq V] in
theorem indexed_reindex : (G.reindex (orderPerm o)).indexed = G.indexedBy o := by
  simp [indexed,indexedBy,reindex,orderPerm,Function.comp_def]

omit [DecidableEq V] [Fintype V] in
theorem flatten_reindex (x : E → ℝ) : COO.flatten x = (x ∘ (orderPerm o).symm) ∘ o := by
  funext i
  simp [COO.flatten,orderPerm]

end GraphAlgorithms.Congestion.Network
