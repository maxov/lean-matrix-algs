import UniformCut.SparseTests
import MatrixAlgorithms.Banked.Vector

noncomputable section
namespace UniformCut.SparseTests
open CutCertificate
variable {A B : Type}

section RAM
open RealRAM
variable {n : ℕ} {xs : List A} {key : A → B} {amount : A → ℝ} {s : Memory}

/-- Input to the accumulation kernel, after computing keys and increments.
    Natural bank 1 contains destination indices, real bank 1 the increments. -/
structure Stored (encode : B ≃ Fin n) (xs : List A) (key : A → B) (amount : A → ℝ)
    (s : Memory) : Prop where
  size : s.nat 0 0 = n
  entries : s.nat 0 1 = xs.length
  indices : ∀ i : Fin xs.length, s.nat 1 i = (encode (key (xs.get i))).val
  increments : Holds 1 (amount ∘ xs.get) s

def scatterRAM : Extended 0 :=
  zeros (header 0) 2 ;;
  RealRAM.scatter (header 1) 2 (.load 1 idx) (.load 1 idx)

variable [DecidableEq B] {encode : B ≃ Fin n}

/-- One loop handles capacities, scores and prices. Initialization is paid
    separately from the updates charged by the controller. -/
theorem scatterRAM_spec (h : Stored encode xs key amount s) :
    Hoare scatterRAM (· = s) (fun t => ScalarFrame 2 s t ∧
      Holds 2 ((scatter xs key amount).1 ∘ encode.symm) t)
      ((3 + n * 5) + (3 + (scatter xs key amount).2 * 11)) := by
  rw [scatter_cost]
  apply (zeros_spec s (header 0) 2 h.size).bind
  rintro u ⟨f, hu⟩
  apply (RealRAM.scatter_spec emptyEnv u (header 1) 2 (.load 1 idx) (.load 1 idx)
    (encode ∘ key ∘ xs.get) (amount ∘ xs.get) 0
    (show u.nat 0 1 = xs.length by rw [f.nat, h.entries]) hu ?_).post
  · rintro t ⟨g, ht⟩
    refine ⟨f.trans g, fun j => ?_⟩
    rw [ht j, Function.comp_apply, scatter_spec, total_get]
    simp [Equiv.symm_apply_eq]
  intro i t g
  have fg := f.trans g
  change t.nat 1 i = _ ∧ t.scalar 1 i = _
  rw [fg.nat, h.indices i, fg.keep (by decide) h.increments i]
  exact ⟨rfl, rfl⟩

private theorem store_time (s : Memory) (count : NatExpr 0 true) (b : BankId) (dest : NatExpr 1 true) (x : ScalarExpr 1 true) :
    (Code.run (.forRange count (.store b dest x)) emptyEnv s).usage.steps =
      count.cost + 1 + count.read emptyEnv s * (dest.cost + x.cost + 1 + 2) := by
  simp only [Code.run, NatExpr.eval, Usage.append]
  apply congrArg (count.cost + 1 + ·)
  generalize count.read emptyEnv s = m
  induction m with
  | zero => simp [iterations]
  | succ m ih => rw [iterations, Nat.succ_mul]; exact congrArg (· + (dest.cost + x.cost + 1 + 2)) ih

/-- Exact execution time, including the header reads and loop control,
    relates the controller's update count to Real RAM instructions. -/
theorem scatterRAM_time (h : Stored encode xs key amount s) :
    (scatterRAM.run emptyEnv s).usage.steps = (3 + n * 5) + (3 + (scatter xs key amount).2 * 11) := by
  let t := ((zeros (header 0) 2).run emptyEnv s).value
  have ht : t.nat = s.nat := (zeros_spec s (header 0) 2 h.size s rfl).1.1.nat
  change ((zeros (header 0) 2).run emptyEnv s).usage.steps +
    ((RealRAM.scatter (header 1) 2 (.load 1 idx) (.load 1 idx)).run emptyEnv t).usage.steps = _
  rw [zeros, tabulate, RealRAM.scatter, store_time, store_time]
  change 3 + s.nat 0 0 * 5 + (3 + t.nat 0 1 * 11) = _
  rw [ht, h.size, h.entries, scatter_cost]

end RAM

end UniformCut.SparseTests
