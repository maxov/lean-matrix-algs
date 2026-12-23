import Algorithms.Graph.LapMatrix.Solve
import Applications.Cut.Uniform.Network.Theory.Electrical
import Applications.Cut.Uniform.Solver.Theory.VerifySolve

/-! A deterministic dense implementation of a single diagonal-plus-Laplacian solve.
Both the rate systems and the stopped walk have this form. -/

namespace UniformCut.RAM
open MatrixAlgorithms (Vec)
open GraphAlgorithms Matrix
noncomputable section

variable {n m : ℕ} (G : GraphAlgorithms.Graph n m) {d : Vec n} {L D W : ℝ}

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

/-- The exact solution meets every relative energy and residual tolerance. -/
def Correct (d rhs y : Vec n) : Prop :=
    SDD.applyM (List.finRange n) (List.finRange m) G.src G.dst d G.weight y = rhs ∧
    (∀ ε, SDD.Approx (List.finRange n) (List.finRange m) G.src G.dst d G.weight rhs y ε) ∧
    (∀ τ, SDD.Passes (List.finRange n) (List.finRange m) G.src G.dst d G.weight rhs y τ)

theorem exact_correct (pos : ∀ i, 0 < d i) {rhs y : Vec n}
    (sol : (diagonal d + G.lap) *ᵥ y = rhs) : Correct G d rhs y := by
  rw [mulVec_eq_applyM] at sol
  refine ⟨sol, fun ε => ⟨y, sol, ?_⟩, fun τ => ?_⟩
  · have nonneg : 0 ≤ SDD.energy (List.finRange n) (List.finRange m) G.src G.dst d G.weight y y :=
      add_nonneg
        (CutCertificate.total_nonneg _ _ fun i => mul_nonneg (pos i).le (mul_self_nonneg _))
        (CutCertificate.total_nonneg _ _ fun e => mul_nonneg (G.nonneg e) (mul_self_nonneg _))
    exact le_trans (by simp [SDD.energy, Spectral.form, CutCertificate.total_finRange])
      (mul_nonneg (sq_nonneg ε) nonneg)
  · simpa [SDD.Passes, sol, Spectral.dot, CutCertificate.total_finRange] using mul_self_nonneg τ

open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open MatrixAlgorithms

/-- The first entry point accepts the matrix itself. -/
theorem dense_solve_spec (b : SDD.Bounds d G.weight L D W) (rhs : Vec n)
    {w : ℕ} (hw : Cslib.WordRAM.logWidth 8 n ≤ w) :
    let A := diagonal d + G.lap
    ∃ y, ExecutesSlice (M := real) w (Elimination.solveProgram.program 16)
      (.initList (.inl 0) (Elimination.rhsEnc.encode ⟨⟨n,A⟩,rhs⟩))
      (vectorEnc.encode (List.ofFn y)) (Elimination.solveTime n+10) ∧ Correct G d rhs y := by
  intro A
  have unit : IsUnit A.det := sdd_isUnit G b
  refine ⟨A⁻¹ *ᵥ rhs,?_,exact_correct G b.pos (by
    change A *ᵥ _ = _
    rw [mulVec_mulVec,Matrix.mul_nonsing_inv A unit,one_mulVec])⟩
  have run := Elimination.solve_cast A (RingHom.id ℝ) unit rhs hw
  rw [Elimination.gaussJordan_eq] at run
  exact run

/-- From three edge arrays, the diagonal and the right-hand side. -/
theorem solve_spec (b : SDD.Bounds d G.weight L D W) (rhs : Vec n)
    {w : ℕ} (hw : Cslib.WordRAM.logWidth 8 (n^3+m) ≤ w) :
    let a : LapMatrix.System := ⟨⟨n,m,G,d⟩,rhs⟩
    ∃ y, ExecutesSlice (M := real) w (LapMatrix.solve.program 16)
      (.initList (.inl 0) (LapMatrix.sysEnc.encode a))
      (vectorEnc.encode (List.ofFn y)) (LapMatrix.solveTime n m+1) ∧ Correct G d rhs y := by
  intro a
  have unit : IsUnit a.A.det := sdd_isUnit G b
  obtain ⟨t,y,run,out,eq,_⟩ := LapMatrix.solve_eq unit (LapMatrix.init hw)
  exact ⟨y,out.halt run (lt_of_lt_of_le (by decide : LapMatrix.solve.size < 2^8)
    (Nat.pow_le_pow_right (by decide) (space_of_width hw).1)),exact_correct G b.pos eq⟩

theorem solve_work : UniformSearchComputableInOLogWord LapMatrix.sysEnc vectorEnc
    (fun a => ∃ L D W, SDD.Bounds a.x a.G.weight L D W)
    (fun a l => ∃ y, l = List.ofFn y ∧ Correct a.G a.x a.b y)
    LapMatrix.System.size (· + 1) := by
  apply (LapMatrix.solve_time.solves ?_).work (k := 8) (c := 127)
    (by decide) (by decide) (by decide) (fun _ _ _ hw _ => LapMatrix.init hw)
  · intro a _
    unfold LapMatrix.solveTime LapMatrix.System.size
    have := Elimination.cubic_terms a.n
    omega
  · rintro a ⟨_,_,_,box⟩
    have unit : IsUnit a.A.det := sdd_isUnit _ box
    refine ⟨a.solution,rfl,exact_correct a.G box.pos ?_⟩
    change a.A *ᵥ (a.A⁻¹ *ᵥ a.b) = a.b
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ unit,one_mulVec]

end
end UniformCut.RAM
