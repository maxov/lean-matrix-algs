import Applications.Cut.Uniform.Examples.Theory.Chain
import Applications.Cut.Uniform.Solver.Sparse
import Algorithms.Graph.Examples.Theory.Path

/-! Two query paths with different assumptions, including actual RAM budgets. -/
namespace UniformCut.SparseChecks
noncomputable section
open GraphAlgorithms GraphAlgorithms.Refinement MatrixAlgorithms MatrixAlgorithms.SparseFactor Matrix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {w : ℕ}

/-- With shift two the four-vertex path needs no supplied factor.
The caller supplies only d, b, the weighted graph and the precision. -/
theorem standalone_path (rhs : Vec 4) (hw : Cslib.WordRAM.logWidth 9 32 ≤ w) :
    let G := GraphAlgorithms.Electrical.path
    let a : Problem := ⟨⟨⟨4,3,G,fun _ => 2⟩,rhs⟩,3⟩
    ∃ y j, ExecutesSlice (M := real) w (standalone.program 17)
      (.initList (.inl 0) (Refinement.enc.encode a)) (vectorEnc.encode (List.ofFn y)) j ∧
      j ≤ 5302 ∧ SDD.Approx (List.finRange 4) (List.finRange 3) G.src G.dst
        (fun _ => 2) G.weight rhs y (1/8) := by
  intro G a
  have box : SDD.Bounds (fun _ : Fin 4 => 2) GraphAlgorithms.Electrical.path.weight 2 2 1 :=
    ⟨by norm_num, by norm_num, by norm_num, fun _ => ⟨le_rfl, le_rfl⟩,
      fun i => ⟨GraphAlgorithms.Electrical.path.nonneg i, le_rfl⟩⟩
  have dom : ∀ i, GraphAlgorithms.Electrical.path.degree i ≤ 2 := by
    intro i
    simp only [GraphAlgorithms.Graph.degree, Pi.add_apply, GraphAlgorithms.Graph.gather, Fin.sum_univ_three]
    fin_cases i <;> simp (config := { decide := true }) [GraphAlgorithms.Electrical.path] <;> norm_num
  rw [show (1:ℝ)/8 = (2^3)⁻¹ by norm_num]
  exact RAM.dominant_solve _ box dom rhs 3 hw

theorem supplied_chain (rhs : Vec 3) (hw : Cslib.WordRAM.logWidth 8 32 ≤ w) :
    let a : Given := ⟨⟨⟨⟨3,2,chain,1⟩,rhs⟩,3⟩,factor.raw⟩
    ∃ y j, ExecutesSlice (M := real) w (Refinement.query.program 17)
      (.initList (.inl 0) (supplied.encode a)) (vectorEnc.encode (List.ofFn y)) j ∧
      j ≤ 4791 ∧ SDD.Approx (List.finRange 3) (List.finRange 2) chain.src chain.dst
        1 chain.weight rhs y (1/8) := by
  intro a
  have box : SDD.Bounds (1 : Vec 3) chain.weight 1 1 1 :=
    ⟨one_pos, one_pos, zero_le_one, fun _ => ⟨le_rfl, le_rfl⟩,
      fun i => ⟨chain.nonneg i, le_rfl⟩⟩
  rw [show (1:ℝ)/8 = (2^3)⁻¹ by norm_num]
  exact RAM.sparse_query _ box rhs factor chain_good 3 hw

end
end UniformCut.SparseChecks
