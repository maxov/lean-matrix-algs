import Algorithms.Solvers.Richardson.NormalWork

/-! A rectangular operator with duplicate coordinates. The forward product
is [3x, −x]. With weights [2,4] and shift 2 the normal matrix is [24]. -/
namespace MatrixAlgorithms.Normal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic Operator
open scoped Matrix
noncomputable section

private def a : COO 2 1 3 := ⟨![0,0,1],![0,0,0],![1,2,-1]⟩
private def d : Vec 2 := ![2,4]
private def p : Vec 1 := ![1/24]
private def b : Vec 1 := ![48]
private abbrev test := problem a d 2 p 0 b 1 2

private theorem image (x : Vec 1) : op.action test.a x 0 = 24*x 0 := by
  change op.action (data a d 2) x 0 = _
  rw [action,normal_apply]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,
    Fin.sum_univ_two,Fin.sum_univ_one,Matrix.transpose_apply,Matrix.diagonal_apply]
  norm_num [COO.matrix,a,d,Fin.sum_univ_succ]
  ring

private theorem update (x : Vec 1) : Solver.step op diagonal.plan test x = ![2] := by
  funext i
  fin_cases i
  change x 0 + 1 * (Matrix.diagonal p *ᵥ (b - op.action test.a x)) 0 = 2
  rw [Matrix.mulVec_diagonal,Pi.sub_apply,image]
  norm_num [p,b]
  ring

example : ∃ t, ExecutesSlice (M := real) 12 ((Solver.program op diagonal.plan).program 0)
    (.initList (.inl 0) ((Solver.encoding op diagonal.plan).encode test)) [.inl 1,.inr 2] t ∧
      t ≤ 997 := by
  obtain ⟨t,run,cost⟩ := Solver.run_at op diagonal.plan test (w := 12)
    (by decide) (by decide) (by decide)
  have answer : Solver.solve op diagonal.plan test = [2] := by
    change List.ofFn (Solver.step op diagonal.plan test (Solver.step op diagonal.plan test 0)) = _
    rw [update]
    rfl
  rw [answer] at run
  have bound := Solver.envelope op diagonal.plan test (T := 419) (U := 14)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  exact ⟨_,run,cost.trans bound⟩

end
end MatrixAlgorithms.Normal
