import GraphAlgorithms.Banked.SparseSolve
import UniformCut.DenseSolve
import UniformCut.Precision

/-! The sparse solver targets the paper's relative energy condition.
It never assumes exact voltages or an exact inverse in memory. -/
namespace UniformCut.RAM
noncomputable section
open RealRAM MatrixAlgorithms.SparseFactor Matrix
variable {n m : ℕ} (G : RealRAM.Graph n m) {d : Vec n} {L D W : ℝ}

theorem energy_eq_quad (d x : Vec n) :
    SDD.energy (List.finRange n) (List.finRange m) G.src G.dst d G.weight x x =
      quad (system G d) x := by
  simp only [SDD.energy, Spectral.form, CutCertificate.total_finRange,
    system_energy, RealRAM.Graph.energy_eq, diagEnergy, sq]

theorem factor_approx (box : SDD.Bounds d G.weight L D W) (rhs : Vec n)
    (F : Factor n) (good : Good F (system G d)) (p : ℕ) :
    SDD.Approx (List.finRange n) (List.finRange m) G.src G.dst d G.weight rhs
      (iterate F (system G d) rhs (4*p)) ((2:ℝ)^p)⁻¹ := by
  let A := system G d
  let x := A⁻¹ *ᵥ rhs
  have sol : A *ᵥ x = rhs := by
    have unit : IsUnit A.det := sdd_isUnit G box
    unfold x
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv A unit, one_mulVec]
  refine ⟨x, (mulVec_eq_applyM G d x).symm.trans sol, ?_⟩
  rw [energy_eq_quad, energy_eq_quad]
  simpa only [one_div, inv_pow] using! accuracy F A (system_symm G d) good sol p

def approximateOutput (d rhs : Vec n) (ε : ℝ) : Assertion := fun t =>
  Input G d rhs t ∧ ∃ y, Holds 6 y t ∧
    SDD.Approx (List.finRange n) (List.finRange m) G.src G.dst d G.weight rhs y ε

/-- Given a good factor, all calls use one uniform deterministic program.
The factor and the input survive for future right-hand sides. -/
theorem sparse_query (box : SDD.Bounds d G.weight L D W) (rhs : Vec n)
    (F : Factor n) (good : Good F (system G d)) (p : ℕ) :
    Hoare program (fun s => Input G d rhs s ∧ Stored F s ∧ s.nat 0 2 = p)
      (fun t => Stored F t ∧ approximateOutput G d rhs ((2:ℝ)^p)⁻¹ t)
      (time n m F.ops.length p) := by
  apply (program_spec G d rhs F p).post
  exact fun _ h => ⟨h.2.1, h.1, _, h.2.2, factor_approx G box rhs F good p⟩

/-- Compose any successful factor builder with the query program. The list
can vary by execution. Its length and construction time are both charged. -/
theorem build_and_query (box : SDD.Bounds d G.weight L D W) (rhs : Vec n)
    (build : Extended 0) (initial : Assertion) (setup q p : ℕ)
    (builder : Hoare build initial (fun t => Input G d rhs t ∧ t.nat 0 2 = p ∧
      ∃ F, Stored F t ∧ Good F (system G d) ∧ F.ops.length ≤ q) setup) :
    Hoare (build ;; program) initial (approximateOutput G d rhs ((2:ℝ)^p)⁻¹)
      (setup + time n m q p) := by
  apply builder.bind
  rintro t ⟨h,hp,F,stored,good,len⟩
  apply (sparse_query G box rhs F good p).weaken _ (fun _ ht => ht.2)
  · unfold time
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  · rintro u rfl
    exact ⟨h,stored,hp⟩

/-- Specialize to exactly the accuracy required by the rate and walk lemmas. -/
theorem sparse_precision (box : SDD.Bounds d G.weight L D W) (rhs : Vec n)
    (F : Factor n) (good : Good F (system G d)) (p j : ℕ) :
    Hoare program (fun s => Input G d rhs s ∧ Stored F s ∧
        s.nat 0 2 = Conditioning.solverBits p j)
      (fun t => Stored F t ∧ approximateOutput G d rhs (Conditioning.accuracy p j) t)
      (time n m F.ops.length (Conditioning.solverBits p j)) :=
  sparse_query G box rhs F good _

/-- No supplied factor for this subclass. Weighted degrees, pivots, and
every sparse residual and correction are included in the budget. -/
theorem dominant_solve (box : SDD.Bounds d G.weight L D W) (dom : ∀ i, G.degree i ≤ d i)
    (rhs : Vec n) (p : ℕ) :
    Hoare standalone (fun s => Input G d rhs s ∧ s.nat 0 2 = p)
      (approximateOutput G d rhs ((2:ℝ)^p)⁻¹)
      (23 + 22*n + 22*m + 4*p*(26 + 40*n + 40*m)) := by
  rw [show 23 + 22*n + 22*m + 4*p*(26 + 40*n + 40*m) = setupTime n m + time n m 0 p by
    unfold setupTime time; ring]
  apply (standalone_spec G d rhs box.pos p).post
  exact fun _ h => ⟨h.1, _, h.2.2, factor_approx G box rhs _ (local_good G d box.pos dom) p⟩

end
end UniformCut.RAM
