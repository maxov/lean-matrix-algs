import GraphAlgorithms.Banked.ElectricalMatrix
import MatrixAlgorithms.Banked.Inverse
import UniformCut.Electrical
import UniformCut.VerifySolve

/-! A deterministic dense implementation of a single diagonal-plus-Laplacian solve.
Both the rate systems and the stopped walk have this form. -/

namespace UniformCut.RAM
open RealRAM Matrix
noncomputable section

variable {n m : ℕ} (G : RealRAM.Graph n m) {d : Vec n} {L D W : ℝ}

theorem mulVec_eq_applyM (d x : Vec n) :
    (diagonal d + G.lap) *ᵥ x =
      SDD.applyM (List.finRange n) (List.finRange m) G.src G.dst d G.weight x := by
  rw [add_mulVec, G.lap_eq_rates]
  funext i
  rw [Pi.add_apply, mulVec_diagonal]
  rfl

/-- A positive shift suffices, including on disconnected graphs with loops. -/
theorem sdd_isUnit (b : SDD.Bounds d G.weight L D W) :
    IsUnit (diagonal d + G.lap).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y h
  rw [mulVec_eq_applyM, mulVec_eq_applyM] at h
  exact Rates.solve_unique (List.finRange n) _ d x y List.mem_finRange
    (b.nn (List.finRange m) G.src G.dst) b.pos (congrFun h)

/-- The exact solution in bank 6 meets every relative energy and residual tolerance. -/
def solveOutput (d rhs : Vec n) : Assertion := fun t =>
  ∃ y, Holds 6 y t ∧
    SDD.applyM (List.finRange n) (List.finRange m) G.src G.dst d G.weight y = rhs ∧
    (∀ ε, SDD.Approx (List.finRange n) (List.finRange m) G.src G.dst d G.weight rhs y ε) ∧
    (∀ τ, SDD.Passes (List.finRange n) (List.finRange m) G.src G.dst d G.weight rhs y τ)

/-- Bank 1 already contains the dense matrix and bank 5 the right-hand side. -/
theorem dense_solve_spec (b : SDD.Bounds d G.weight L D W) (rhs : Vec n) :
    Hoare Dense.solve (Dense.Input (diagonal d + G.lap) rhs)
      (solveOutput G d rhs) (Dense.solveTime n) := by
  apply (Dense.solve_spec (sdd_isUnit G b) rhs).post
  rintro t ⟨y, hy, sol⟩
  rw [mulVec_eq_applyM] at sol
  refine ⟨y, hy, sol, fun ε => ⟨y, sol, ?_⟩, fun τ => ?_⟩
  · have nonneg : 0 ≤ SDD.energy (List.finRange n) (List.finRange m) G.src G.dst d G.weight y y :=
      add_nonneg
        (CutCertificate.total_nonneg _ _ fun i => mul_nonneg (b.pos i).le (mul_self_nonneg _))
        (CutCertificate.total_nonneg _ _ fun e => mul_nonneg (G.nonneg e) (mul_self_nonneg _))
    exact le_trans (by simp [SDD.energy, Spectral.form, CutCertificate.total_finRange])
      (mul_nonneg (sq_nonneg ε) nonneg)
  · simpa [SDD.Passes, sol, Spectral.dot, CutCertificate.total_finRange] using mul_self_nonneg τ

/-- Replace the unit shift in the assembled matrix by the diagonal in bank 4. -/
def shiftDiagonal : Extended 0 := scatter (header 0) 1 (Dense.offset (header 0) idx idx)
  (.sub (.load 4 idx) .one)

theorem shiftDiagonal_spec {s : Memory} (hn : s.nat 0 0 = n) (hd : Holds 4 d s)
    (mat : Holds 1 (Dense.flat (1 + G.lap)) s) :
    Hoare shiftDiagonal (· = s)
      (fun t => ScalarFrame 1 s t ∧ Holds 1 (Dense.flat (diagonal d + G.lap)) t)
      (3 + n * 21) := by
  apply (scatter_spec emptyEnv s (header 0) 1 (Dense.offset (header 0) idx idx)
    (.sub (.load 4 idx) .one) (fun i => finProdFinEquiv (i, i))
    (fun i => d i - 1) _ hn mat ?_).post
  · rintro t ⟨f, out⟩
    refine ⟨f, fun k => ?_⟩
    let p : Fin n × Fin n ≃ Fin (n*n) := finProdFinEquiv
    obtain ⟨⟨i,j⟩,rfl⟩ := p.surjective k
    have cell (A : Dense.Mat n n) : Dense.flat A (p (i,j)) = A i j := by
      change A (p.symm (p (i,j))).1 (p.symm (p (i,j))).2 = _
      rw [p.symm_apply_apply]
    rw [out]
    simp only [cell]
    by_cases h : i = j
    · subst j
      simp [p]
      ring
    · simp [p, h, Ne.symm h, ite_and]
  intro i t f
  change i.val + t.nat 0 0 * i.val = _ ∧ t.scalar 4 i - 1 = _
  rw [f.nat, hn, f.keep (by decide) hd i]
  exact ⟨rfl, rfl⟩

/-- Assemble from the edge list, adjust the diagonal, then repurpose the
    edge count as the column count of the dense matrix. -/
def solve := Electrical.Assembly.build ;; shiftDiagonal ;;
  .storeNat 0 (.lit 1) (header 0) ;; Dense.solve

/-- One exact solve from the graph, diagonal in bank 4 and RHS in bank 5.
    The budget includes the dense assembly, header change and elimination. -/
theorem solve_spec (b : SDD.Bounds d G.weight L D W) (rhs : Vec n) :
    Hoare solve (fun s => G.Stored s ∧ Holds 4 d s ∧ Holds 5 rhs s)
      (solveOutput G d rhs) (43 + 49*n + 69*n^2 + 75*n^3 + 96*m) := by
  rw [show 43 + 49*n + 69*n^2 + 75*n^3 + 96*m =
    Electrical.Assembly.cost n m + ((3 + n*21) + (4 + Dense.solveTime n)) by
      unfold Electrical.Assembly.cost
      rw [Dense.solve_polynomial]
      ring]
  apply liftHoare
  rintro s ⟨g, hd, hx⟩
  apply (Electrical.Assembly.build_spec G g).bind
  rintro t ⟨f, mat⟩
  apply (shiftDiagonal_spec G (g.keep f (by decide)).vertices (f.keep (by decide) hd) mat).bind
  rintro u ⟨k, shifted⟩
  refine Hoare.seq ?_ (dense_solve_spec G b rhs)
  intro v hv
  subst v
  refine ⟨?_, le_rfl⟩
  change Dense.Input _ rhs (u.writeNat 0 1 (u.nat 0 0))
  have hn : u.nat 0 0 = n := (g.keep (f.trans k) (by decide)).vertices
  exact ⟨by simp [Memory.writeNat, hn], by simp [Memory.writeNat, hn], shifted,
    (f.trans k).keep (by decide) hx⟩

end
end UniformCut.RAM
