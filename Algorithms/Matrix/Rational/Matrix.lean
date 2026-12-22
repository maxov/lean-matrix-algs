import Algorithms.Matrix.Rational.Table
import Algorithms.Matrix.Elimination.SolvePair
import Algorithms.Matrix.Elimination.Gram

/-! The same assembled programs over the rational algebraic RAM.
The zero matrix is still returned on singular inversion. All costs here
are arithmetic instruction counts, independent of fraction height. -/
namespace MatrixAlgorithms.Rational
open MatrixAlgorithms.Dense MatrixAlgorithms.Elimination Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open scoped Matrix
noncomputable section
variable {m n w : ℕ}

open RAMLib.Algebraic.Rational

theorem inverse_work :
    UniformComputableInOLogWord (squareEnc ℚ) (squareEnc ℚ) invert Square.n (fun n => n^3+1) := by
  refine function square square_cast ?_ inverse_cubic
  intro a
  have same : invert (square a) = square (invert a) := by
    simp only [invert,square,map_inverse]
  rw [same,square_cast]

def rhs (a : RHS ℚ) : RHS := ⟨square a.toSquare,Rat.castHom ℝ ∘ a.b⟩
def two (a : Two ℚ) : Two := ⟨rhs a.toRHS,Rat.castHom ℝ ∘ a.c⟩

theorem rhs_cast (a : RHS ℚ) :
    rhsEnc.encode (rhs a) = ((rhsEnc ℚ).encode a).map value := by
  change squareEnc.encode (square a.toSquare) ++
    vectorEnc.encode (List.ofFn (fun i => (a.b i : ℝ))) =
    (((squareEnc ℚ).encode a.toSquare ++ vector.encode (List.ofFn a.b))).map value
  rw [List.map_append,square_cast,vector_cast]

theorem solution_cast (a : RHS ℚ) :
    vectorEnc.encode (solution (rhs a)) = (vector.encode (solution a)).map value := by
  simp only [solution,rhs,square,map_solution]
  exact vector_cast _

theorem solve_work :
    UniformComputableInOLogWord (rhsEnc ℚ) vector solution (fun a => a.n) (fun n => n^3+1) :=
  function rhs rhs_cast solution_cast solve_cubic

theorem solve_time (a : RHS ℚ) (hw : Cslib.WordRAM.logWidth 8 a.n ≤ w) :
    ExecutesSlice w ((solveProgram.program 16).map lower)
      (.initList (.inl 0) ((rhsEnc ℚ).encode a)) (vector.encode (solution a)) (solveTime a.n+10) := by
  rw [← slice_iff,← rhs_cast,← solution_cast]
  have h : solveReady w (rhs a) (initial (rhsEnc.encode (rhs a))) := by
    refine ⟨rfl,initial_slice _,?_⟩
    simp only [rhs,square,base,lastCell,scratch]
    nlinarith [square_space hw]
  obtain ⟨t,run,out,_⟩ := computeSolve h
  have space := h.2.2
  unfold scratch at space
  exact (out.answer (by unfold colBase; omega)).halt run (lt_of_lt_of_le (by decide : solveProgram.size < 2^8)
    (Nat.pow_le_pow_right (by decide) (space_of_width hw).1))

theorem two_cast (a : Two ℚ) :
    twoEnc.encode (two a) = ((twoEnc ℚ).encode a).map value := by
  change rhsEnc.encode (rhs a.toRHS) ++
    vectorEnc.encode (List.ofFn (fun i => (a.c i : ℝ))) =
    (((rhsEnc ℚ).encode a.toRHS ++ vector.encode (List.ofFn a.c))).map value
  rw [List.map_append,rhs_cast,vector_cast]

abbrev pairEnc := encProd vector vector

theorem solutions_cast (a : Two ℚ) :
    resultEnc.encode (solutions (two a)) = (pairEnc.encode (solutions a)).map value := by
  simp only [solutions,resultEnc,pairEnc,encProd_encode,two,List.map_append,
    rhs,square,map_solution]
  exact congrArg₂ List.append (solution_cast a.toRHS) (vector_cast (a.A⁻¹ *ᵥ a.c))

theorem pair_work :
    UniformComputableInOLogWord (twoEnc ℚ) pairEnc solutions (fun a => a.n) (fun n => n^3+1) :=
  function two two_cast solutions_cast pair_cubic

theorem pair_time (a : Two ℚ) (hw : Cslib.WordRAM.logWidth 8 a.n ≤ w) :
    ExecutesSlice w ((pairProgram.program 23).map lower)
      (.initList (.inl 0) ((twoEnc ℚ).encode a)) (pairEnc.encode (solutions a)) (pairTime a.n+1) := by
  rw [← slice_iff,← two_cast,← solutions_cast]
  exact pair_run hw

def independent (a : Table ℚ) : ℚ := if (a.A * a.Aᵀ).det = 0 then 0 else 1

theorem independent_iff (a : Table ℚ) : independent a = 1 ↔ LinearIndependent ℚ a.A.row := by
  rw [← row_gram_iff,independent]
  split <;> simp_all

theorem gram_cast (a : Table ℚ) :
    encReal.encode (gramFlag (table a)) = (scalar.encode (independent a)).map value := by
  have det : ((table a).A * (table a).Aᵀ).det = (Rat.castHom ℝ) (a.A * a.Aᵀ).det := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul]
    rfl
  simp only [gramFlag,success,det,independent,Rat.coe_castHom,Rat.cast_eq_zero]
  split <;> simp [encReal,scalar,value]

theorem rank_work : UniformComputableInOLogWord (tableEnc ℚ) scalar independent
    (fun a => a.m^3+a.m^2*a.n) (· + 1) :=
  function table table_cast gram_cast gram_work

theorem gram_time (a : Table ℚ) (hw : Cslib.WordRAM.logWidth 8 (a.m^3+a.m^2*a.n) ≤ w)
    (hd : a.n < 2^w) :
    ExecutesSlice w ((gramCheck.program 6).map lower)
      (.initList (.inl 0) ((tableEnc ℚ).encode a)) (scalar.encode (independent a))
        (gramTime a.m a.n) := by
  rw [← slice_iff,← table_cast,← gram_cast]
  exact gramCheck_spec (table a).A hw hd

end
end MatrixAlgorithms.Rational
