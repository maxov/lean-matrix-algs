import Algorithms.Graph.Congestion.Theory.Position
import Algorithms.Matrix.Sparse.Theory.Support

/-! Implicit projections from sparse reversible averaging operators.
Only one scalar per vertex is needed to apply an earlier update to
a new sign vector. -/
noncomputable section
namespace GraphAlgorithms.Congestion
open Finset SC MatrixAlgorithms
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {w : V → ℝ} {K X : V → V → ℝ}

omit [DecidableEq V] in
theorem projection_diffuse (w : V → ℝ) (K X : V → V → ℝ) (ε : V → Bool) :
    projection (diffuse w K X) ε = average w K (projection X ε) := by
  ext u
  simp only [projection,proj,diffuse,average,← mul_div_assoc,← sum_div]
  congr 1
  simp only [mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem projection_initial (ε : V → Bool) : projection initial ε = fun u => sg (ε u) := by
  ext u
  simp [projection,proj,initial,mul_ite]

def coefficients (w : V → ℝ) (K : V → V → ℝ) (u v : V) :=
  (K u v + if u = v then w u else 0)/(2*w u)

theorem Coupling.apply (h : Coupling w K) (x : V → ℝ) (u : V) :
    (∑ v, coefficients w K u v * x v) = average w K x u := by
  simp only [coefficients,average,div_mul_eq_mul_div,← sum_div,← mul_div_assoc,
    add_mul,mul_add,sum_add_distrib,← sum_mul,h.row,ite_mul]
  simp
  ring

namespace Network
variable {G : Network V E} {P : V → V} {A W U L : Finset V} {φ ε : ℝ} {p : V → ℝ}

theorem coupling_support (h : Coupling (masked U w) K) (sub : U ⊆ A)
    {u v} (nz : K u v ≠ 0) : u ∈ A ∧ v ∈ A := by
  have mem (x y) (ne : K x y ≠ 0) : x ∈ A := by
    have ht := (single_le_sum (fun i _ => h.pos x i) (mem_univ y)).trans (h.row x).le
    by_contra ha
    have hu : x ∉ U := mt (@sub x) ha
    simp [masked,hu] at ht
    exact ne (le_antisymm ht (h.pos _ _))
  exact ⟨mem u v nz,mem v u (by rwa [h.symm])⟩

/-- A single coordinate matrix works for every future projection. -/
theorem Response.operator (r : G.Response P A W U φ ε p K) (sub : W ⊆ A) :
    ∃ z, z ≤ 4*A.card + 2*(live (G.induced A).cap).card ∧
    ∃ F : COO A.card A.card z, ∀ x : V → ℝ,
      F.matrix.mulVec (COO.pack A x) =
        COO.pack A (average (masked U (G.rootWeight P A)) K x) := by
  let S := entries K ∪ A.image (fun u => (u,u))
  let d := masked U (G.rootWeight P A)
  have bound : S.card ≤ 4*A.card + 2*(live (G.induced A).cap).card := by
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add (r.sparse) card_image_le).trans
    omega
  have inside : ∀ a ∈ S, a.1 ∈ A ∧ a.2 ∈ A := by
    rintro ⟨u,v⟩ ha
    rcases mem_union.mp ha with e|e
    · exact coupling_support r.joint (r.subset.trans sub) (by simpa [entries] using e)
    obtain ⟨x,hx,eq⟩ := mem_image.mp e
    simp at eq
    grind
  refine ⟨_,bound,COO.ofSupport A A S (coefficients d K) inside,fun x => ?_⟩
  have nz (u) (hu : u ∈ A) (v) (e : coefficients d K u v ≠ 0) : (u,v) ∈ S := by
    by_cases eq : u = v
    · subst v
      exact mem_union_right _ (mem_image_of_mem _ hu)
    apply mem_union_left
    simp only [entries,mem_live]
    intro z
    simp [coefficients,z,eq] at e
  rw [COO.ofSupport_mul _ _ _ _ _ _ nz]
  exact congrArg (COO.pack A) (funext (r.joint.apply x))

end Network
end GraphAlgorithms.Congestion
