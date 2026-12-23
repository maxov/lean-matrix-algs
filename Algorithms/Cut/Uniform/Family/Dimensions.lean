import Algorithms.Cut.Uniform.Family.Code
import Algorithms.Machine.RAM.Growth

/-! The same estimates apply to every branch of the selector.
Packaging a legal scale together with the dimensions lets us take
the maximum of the address bounds without a factor for branch count. -/
noncomputable section
namespace UniformCut.RAM.Family
open RAMLib.Growth

structure Dimensions where
  n : ℕ
  m : ℕ
  b : ℕ
  hn : 2 ≤ n
  density : m ≤ n^2
  scale : b ≤ largest n

namespace Dimensions
abbrev Poly := Polynomial Dimensions.n
abbrev Log := Logarithmic Dimensions.n

theorem n_poly : Poly Dimensions.n := Polynomial.input
theorem m_poly : Poly Dimensions.m := (n_poly.pow 2).mono Dimensions.density
theorem bits_log : Log (fun d => Work.bits d.n) := Logarithmic.bits
theorem b_log : Log Dimensions.b := (bits_log.mul 13).mono Dimensions.scale
theorem b_poly : Poly Dimensions.b := b_log.poly
theorem ticket_log : Log (fun d => ticketWidth d.n) := bits_log.mul 2100000

theorem supremum {f : ℕ → ℕ → ℕ → ℕ}
    (h : Poly fun d => f d.n d.m d.b) :
    Poly fun d => (scales d.n).sup (f d.n d.m) := by
  obtain ⟨k,h⟩ := h
  refine ⟨k,fun d => Finset.sup_le (fun i hi => ?_)⟩
  exact h ⟨d.n,d.m,i,d.hn,d.density,Nat.le_of_lt_succ (Finset.mem_range.mp hi)⟩

theorem coo : Poly fun d => MatrixAlgorithms.COO.width d.m := by
  unfold MatrixAlgorithms.COO.width MatrixAlgorithms.COO.height MatrixAlgorithms.COO.weights
    MatrixAlgorithms.COO.columns
  repeat' first | exact m_poly | apply Polynomial.const | apply Polynomial.add

scoped macro "bound_dimensions" : tactic =>
  `(tactic| with_reducible repeat' first
    | assumption | exact n_poly | exact m_poly | exact b_poly | exact coo
    | apply Polynomial.const | apply Polynomial.add | apply Polynomial.mul
    | apply Polynomial.max | apply Polynomial.pow)

end Dimensions
end UniformCut.RAM.Family
