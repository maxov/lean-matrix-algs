import Algorithms.Matrix.JohnsonLindenstrauss.Theory
import Algorithms.Matrix.Dense.MulVec

/-!
# Running a sign sketch

The executable projection and the dense RAM program both return unscaled
signed sums. Their squared length divided by the number of rows is the
quantity in the probability theorem. The RAM input already contains the
signs as field entries, so its price excludes sampling and encoding.
-/

namespace MatrixAlgorithms.JL
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic SC

variable {k n w : ℕ} {I : Type} [Fintype I]

/-- Apply a table of signs using only additions and negations. -/
def project {R : Type} [AddCommGroup R] (ω : Fin k → I → Bool) (v : I → R) : Fin k → R :=
  fun j => ∑ i, if ω j i then v i else -v i

/-- Exact executable version for rational input. -/
def estimateRat (ω : Fin k → I → Bool) (v : I → ℚ) : ℚ :=
  (∑ j, (project ω v j)^2) / k

theorem project_eq (ω : Fin k → I → Bool) (v : I → ℝ) (j : Fin k) :
    project ω v j = proj v (ω j) := by
  simp [project, proj, sg, ite_mul]

theorem estimateRat_eq (ω : Fin k → I → Bool) (v : I → ℚ) :
    (estimateRat ω v : ℝ) = estimate ω (fun i => (v i : ℝ)) := by
  simp [estimateRat, estimate, ← project_eq, project, apply_ite]

noncomputable section

/-- One call takes a vector and a supplied sign table, each entry stored
as a real `1` or `-1`. -/
def input (ω : Fin k → Fin n → Bool) (v : Vec n) : Dense.Input :=
  ⟨k, n, Matrix.of (fun j i => sg (ω j i)), v⟩

theorem project_run (ω : Fin k → Fin n → Bool) (v : Vec n)
    (wide : Cslib.WordRAM.logWidth 8 (n + 2 + k * (n+1)) ≤ w)
    (fit : InputFits w (Dense.enc.encode (input ω v))) :
    ∃ steps, ExecutesSlice (M := real) w (Dense.program.program 14)
      (.initList (.inl 0) (Dense.enc.encode (input ω v)))
      (vectorEnc.encode (List.ofFn (project ω v))) steps ∧
      steps ≤ k * (9*n+11) + 16 := by
  obtain ⟨hw, room⟩ := space_of_width wide
  have eq : Dense.result (input ω v) = List.ofFn (project ω v) := by
    apply congrArg List.ofFn
    funext j
    rw [project_eq]
    rfl
  rw [← eq]
  exact Dense.mulVec_run _ hw fit (by change 2 * (n + 2 + k * (n+1)) + 2 < _; omega)

/-- The same event controls the output energies for a whole family of RAM
calls. The time bound holds for every table, even on failure. -/
theorem project_family {Q : Type} [Fintype Q] (v : Q → Vec n)
    {ε δ : ℝ} (hε : 0 < ε) (he : ε ≤ 1) (hδ : 0 < δ)
    (hk : rows (Fintype.card Q) ε δ ≤ k) :
    risk (fun ω : Fin k → Fin n → Bool => ∀ q,
      |energy (project ω (v q)) / k - energy (v q)| ≤ ε * energy (v q)) ≤ δ := by
  simpa only [energy, estimate, project_eq] using simultaneous_le v hε he hδ hk

end
end MatrixAlgorithms.JL
