import Algorithms.Solvers.Ellipsoid.Binary.Weak

/-! Run both reductions on a singleton, including dimension zero, with
dimension and precision supplied on separate parts of the input tape. -/
namespace WeakOracleTests
open MatrixAlgorithms.Ellipsoid MatrixAlgorithms.Ellipsoid.Binary Turing.MultiTapeTM

private def origin (d : ℕ) (z : Fin d → ℝ) := z = 0

private def atZero (d : ℕ) (_ : ℚ) : Oracle d := fun _ => some 0

private theorem atZero_cost :
    OraclePolyTime (d := fun x : ℕ × ℚ => x.1)
      (fun x => atZero x.1 x.2) (encProd encUnary encRat) := by
  refine ⟨fun x _ => some (List.replicate x.1 0), by polytime, ?_⟩
  intro x v
  exact congrArg some (List.ext_getElem (by simp) (by simp))

private theorem atZero_spec (d : ℕ) {δ : ℚ} (hp : 0 < δ) :
    WeakOptimization (atZero d δ) (origin d) δ := by
  intro p
  refine ⟨⟨0,rfl,by simp [MatrixAlgorithms.Ellipsoid.embed, dotProduct, sq_nonneg]⟩,fun x hx => ?_⟩
  have hx' : x = 0 := hx.mem
  simp [hx', MatrixAlgorithms.Ellipsoid.embed, dotProduct, Rat.cast_pos (K := ℝ) |>.mpr hp |>.le]

private def fromZero (d : ℕ) (δ : ℚ) := weakSeparate (atZero d (δ/6)) 0 δ

private theorem fromZero_spec (d : ℕ) {δ : ℚ} (hp : 0 < δ) :
    WeakSeparation (fromZero d δ) (origin d) δ := by
  apply weakSeparate_spec (K := origin d) (R := 0) (Or.inr ⟨0, rfl⟩) hp _ _ (atZero_spec d (by positivity))
  · exact convex_singleton 0
  · rintro x (rfl : x = 0)
    simp

example (d : ℕ) {ε : ℚ} (hp : 0 < ε) :
    WeakOptimization (weakOptimize (fromZero d (ε/4)) 0 ε) (origin d) ε := by
  apply weakOptimize_spec hp _ (fromZero_spec d (by positivity))
  rintro x (rfl : x = 0)
  simp

example : OraclePolyTime (d := fun x : ℕ × ℚ => x.1)
    (fun x => weakOptimize (fromZero x.1 (x.2/4)) 0 x.2) (encProd encUnary encRat) :=
  weakOptimize_uniform (d := fun n : ℕ => n) (R := fun _ => 0) (enc := encUnary)
    (family := fromZero) .id' (.const 0)
    (weakSeparate_uniform (d := fun n : ℕ => n) (R := fun _ => 0) (enc := encUnary)
      (family := atZero) .id' (.const 0) atZero_cost)

example (o : Oracle 0) (δ : ℝ) : ¬WeakSeparation o (fun _ => False) δ := by
  intro h
  simpa using h.dim_or_nonempty

-- Large rational inputs near a power of two should use the geometric exponent.
example : scaleBits 0 1 = 0 := by decide +kernel
example : scaleBits 1024 128 = 3 := by decide +kernel
example : scaleBits 1025 128 = 4 := by decide +kernel
example : scaleBits (1048577/1048576) 1 = 1 := by decide +kernel

end WeakOracleTests
