import Algorithms.Graph.Congestion.Theory.Estimate
import Algorithms.Matrix.Sparse.Theory.Groups

/-! Matrix representation of the all-demand certificate. On a closed
block the row returns its signed imbalance and must pass a zero test.
This convention also handles disconnected graphs and empty fibres. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms Matrix
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  (G : Network V E) (ps : List (V → V))

abbrev Row (ps : List (V → V)) := Fin ps.length × V

def capacity (u : Row ps) := G.cut (block (ps.get u.1) u.2)

def factor (i : Fin ps.length) (x : V) :=
  let c := G.capacity ps (i,x)
  if c = 0 then 1 else c⁻¹

def operator := COO.groups ps.get (G.factor ps)

omit [Fintype E] in
theorem row_count : Fintype.card (Row ps) = memberships univ ps := by
  simp [Row,memberships_eq]

def Passes (x : Vec (Fintype.card (Row ps))) (r : ℝ) : Prop :=
  ∀ u, |x (Fintype.equivFin (Row ps) u)| ≤ if G.capacity ps u = 0 then 0 else r

theorem operator_iff (d : V → ℝ) (r : ℝ) :
    G.Passes ps ((G.operator ps).matrix *ᵥ COO.flatten d) r ↔ G.Below ps d r := by
  rw [operator,COO.groups_mul]
  have test (i : Fin ps.length) (u : V) :
      |COO.grouped ps.get (G.factor ps) d (i,u)| ≤
        (if G.capacity ps (i,u) = 0 then 0 else r) ↔
      |∑ v ∈ block (ps.get i) u, d v| ≤ r*G.cut (block (ps.get i) u) := by
    let c := G.capacity ps (i,u)
    let z := ∑ v ∈ block (ps.get i) u, d v
    change |(if c = 0 then 1 else c⁻¹)*z| ≤ (if c = 0 then 0 else r) ↔ |z| ≤ r*c
    by_cases h : c = 0
    · simp [h]
    have pos : 0 < c := lt_of_le_of_ne (G.cut_nonneg _) (Ne.symm h)
    rw [ite_eq_right h,ite_eq_right h,abs_mul,abs_inv,abs_of_pos pos,inv_mul_le_iff₀ pos,mul_comm c]
  simp only [Passes,COO.flatten_at]
  constructor
  · intro pass P m u
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
    exact (test i u).mp (pass (i,u))
  rintro h ⟨i,u⟩
  exact (test i u).mpr (h _ (List.get_mem _ _) _)

variable {G ps} {K : ℝ}

theorem Approximates.operator (h : G.Approximates ps K) (d : V → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    let x := (G.operator ps).matrix *ᵥ COO.flatten d
    (G.Routes d r → G.Passes ps x r) ∧ (G.Passes ps x r → G.Routes d (r*K)) := by
  simp only [operator_iff]
  exact ⟨h.lower d r,h.upper d r hr⟩

end GraphAlgorithms.Congestion.Network
