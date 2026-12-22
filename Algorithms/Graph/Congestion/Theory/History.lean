import Algorithms.Graph.Congestion.Theory.StreamLayer
import Algorithms.Graph.Congestion.Theory.Run

/-! LRW Appendix A. A stack of sparse matrices represents all future
projections of the implicit flow matrix. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open SC Finset MatrixAlgorithms
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {G : Network V E} {P : V → V} {A : Finset V} {φ T : ℝ} {i : ℕ}

def entryLimit (G : Network V E) (A : Finset V) :=
  4*A.card + 2*(live (G.induced A).cap).card

structure Layer (n limit : ℕ) where
  z : ℕ
  bound : z ≤ limit
  op : COO n n z

def Layer.eval {n limit : ℕ} (x : Vec n) (l : Layer n limit) : Vec n := l.op.matrix.mulVec x

def Represented (G : Network V E) (A : Finset V) (i : ℕ) (s : Position V) :=
  ∃ ls : List (Layer A.card (G.entryLimit A)), ls.length ≤ i ∧
    ∀ ε, COO.pack A (projection s.rows ε) =
      ls.foldl Layer.eval (COO.pack A (fun v => sg (ε v)))

theorem init_rep (G : Network V E) (A : Finset V) :
    G.Represented A 0 (.start A) := by
  exact ⟨[],by simp,fun ε => by simp [Position.start,projection_initial]⟩

theorem Play.rep {s t : Position V} {ε : V → Bool}
    (h : G.Play P A φ T s ε t) (sub : s.active ⊆ A)
    (old : G.Represented A i s) : G.Represented A (i+1) t := by
  obtain ⟨ls,len,eq⟩ := old
  rcases h with ⟨_,rfl⟩|⟨_,K,r,e⟩
  · exact ⟨ls,by omega,eq⟩
  obtain ⟨z,b,F,op⟩ := r.stream_operator sub
  refine ⟨ls ++ [⟨z,b.trans (by unfold entryLimit; omega),F⟩],by simpa,fun a => ?_⟩
  rw [e,projection_diffuse,List.foldl_append,← eq,List.foldl_cons,List.foldl_nil]
  exact (op _).symm

theorem Strategy.history {step : Position V → (V → Bool) → Position V}
    (h : G.Strategy P A φ T step) (g : G.Game P A φ T) (t : Fin i → V → Bool) :
    G.Represented A i (play step i (.start A) t) := by
  let I j s := G.Legal P A φ T j s ∧ G.Represented A j s
  have inv : ∀ j s, I j s → ∀ ε, I (j+1) (step s ε) :=
    fun j s old ε => ⟨h.stable g j s old.1 ε,(h j s old.1 ε).rep old.1.subset old.2⟩
  have init : I 0 (.start A) := ⟨g.start,G.init_rep _⟩
  simpa only [zero_add] using (play_invariant inv init t).2

end GraphAlgorithms.Congestion.Network
