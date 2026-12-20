import GraphAlgorithms.IncidenceHistory
import GraphAlgorithms.SamplingWork
import GraphAlgorithms.Banked.CliqueRAM
import GraphAlgorithms.Banked.PivotPool

namespace GraphAlgorithms.Elim.Incidence
open RealRAM
noncomputable section
open Finset
variable {n : ℕ} (D : Finset (Fin n)) (H : Bag n) (k : Fin n)

structure Row (x : Fin n) (l : Bag n) (s : Memory) : Prop where
  len : s.nat 21 x = l.length
  cells : ∀ i (hi : i < l.length),
    s.nat 22 (addr x i) = (other x l[i]).val ∧ s.scalar 22 (addr x i) = l[i].w

structure Rows (H : Bag n) (s : Memory) : Prop where
  dim : s.nat 0 0 = n
  row : ∀ i, Row i (star H i) s

def Marked (s : Memory) := ∀ i : Fin n, s.nat 23 i = if i ∈ D then 1 else 0

variable {H D} {s t : Memory} {W : Region}
theorem Rows.frame (h : Rows H s) (f : Frame W s t)
    (h₀ : ¬ W (.nat 0)) (h₁ : ¬ W (.nat 21)) (h₂ : ¬ W (.nat 22))
    (h₃ : ¬ W (.scalar 22)) : Rows H t := by
  refine ⟨by rw [f.nat _ h₀,h.dim],fun i => ⟨by rw [f.nat _ h₁,(h.row i).len],?_⟩⟩
  intro j hj
  rw [f.nat _ h₂,f.scalar _ h₃]
  exact (h.row i).cells j hj

theorem Marked.frame (h : Marked D s) (f : Frame W s t) (hn : ¬ W (.nat 23)) :
    Marked D t := fun i => by rw [f.nat _ hn,h i]

end
end GraphAlgorithms.Elim.Incidence
