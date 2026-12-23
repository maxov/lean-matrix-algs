import Algorithms.Graph.Basic.Theory
import Algorithms.Matrix.Order.Theory.Nonzero

/-! Divide every edge weight by the smallest positive weight, using the
unit scale when there are no positive edges. The endpoints do not change. -/
noncomputable section
namespace GraphAlgorithms
open MatrixAlgorithms MatrixAlgorithms.Order Matrix
variable {n m : ℕ}

def Graph.unitWeight (G : Graph n m) := unitFactor (List.ofFn G.weight)

theorem Graph.unitWeight_pos (G : Graph n m) : 0 < G.unitWeight := by
  apply unitFactor_pos
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact G.nonneg i

def Graph.inUnits (G : Graph n m) : Graph n m where
  src := G.src
  dst := G.dst
  weight i := G.weight i / G.unitWeight
  nonneg i := div_nonneg (G.nonneg i) G.unitWeight_pos.le

namespace Graph
variable (G : Graph n m)

theorem unitWeight_le {e : Fin m} (pos : 0 < G.weight e) : G.unitWeight ≤ G.weight e := by
  obtain ⟨ne,le⟩ := (leastNonzero_fold (List.ofFn G.weight)).lower (G.weight e)
    (List.mem_ofFn.mpr ⟨e,rfl⟩) pos.ne'
  rw [unitWeight, unitFactor, ite_eq_right ne]
  exact le

theorem inUnits_pos (e : Fin m) : 0 < G.inUnits.weight e ↔ 0 < G.weight e :=
  div_pos_iff_of_pos_right G.unitWeight_pos

theorem inUnits_ge_one {e : Fin m} (pos : 0 < G.inUnits.weight e) :
    1 ≤ G.inUnits.weight e :=
  (one_le_div G.unitWeight_pos).mpr (G.unitWeight_le ((G.inUnits_pos _).mp pos))

theorem inUnits_lap (x : Vec n) :
    G.inUnits.lap *ᵥ x = G.unitWeight⁻¹ • (G.lap *ᵥ x) := by
  have scale : G.inUnits.flux x = G.unitWeight⁻¹ • G.flux x := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, flux, inUnits, div_eq_mul_inv]
    ring
  rw [lap_apply, lap_apply, scale, mulVec_smul]
  rfl

theorem inUnits_energy (x : Vec n) :
    G.inUnits.energy x = G.energy x / G.unitWeight := by
  rw [energy, inUnits_lap, dotProduct_smul, smul_eq_mul, inv_mul_eq_div, energy]

end Graph
end GraphAlgorithms
