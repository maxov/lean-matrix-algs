import Algorithms.Matrix.Operator.Shared

/-! Assembled executions for both placements. The two sparse entries
at (0,0) contribute 6 each to the one-coordinate image. -/
namespace MatrixAlgorithms.Shared
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib Operator
noncomputable section

def duplicate : Request Entries :=
  ⟨1,1,⟨2,fun _ => 0,fun _ => 0,fun _ => 3⟩,fun _ => 2,fun _ => 5⟩

theorem duplicate_value : result triples duplicate = (144,[17]) := by
  let mat : COO 1 1 2 := ⟨fun _ => 0,fun _ => 0,fun _ => 3⟩
  have h : mat.matrix.mulVec (fun _ => 2) = fun _ => 12 := by
    ext i
    fin_cases i
    norm_num [mat,COO.mul_apply,Fin.sum_univ_two]
  let v := mat.matrix.mulVec (fun _ => 2)
  change (dotProduct v v,List.ofFn (v+(fun _ => 5 : Vec 1))) = _
  unfold v
  rw [h]
  norm_num [dotProduct, Fin.sum_univ_one, List.ofFn_succ]

example (reuse : Bool) :
    ∃ t, ExecutesSlice (M := real) 8 ((program sparse reuse).program 19)
      (.initList (.inl 0) ((requestEnc triples).encode duplicate)) [.inr 144,.inl 1,.inr 17] t ∧
        t ≤ 99 := by
  have room : duplicate.limit triples+2+extra reuse duplicate.m+duplicate.m < 2^8 := by
    cases reuse <;> decide
  have run := (verified triples reuse).executesSlice (a := duplicate) (w := 8)
    (s := initial ((requestEnc triples).encode duplicate))
    ⟨rfl,initial_slice _,room⟩ (by cases reuse <;> decide)
  rw [duplicate_value] at run
  exact run

example (reuse : Bool) (x : Vec 2) :
    let z : Request Dense.Mat := ⟨0,2,0,x,0⟩
    ∃ t, ExecutesSlice (M := real) 8 ((program dense reuse).program 19)
      (.initList (.inl 0) ((requestEnc rows).encode z)) [.inr 0,.inl 0] t ∧ t ≤ 38 := by
  intro z
  have room : z.limit rows+2+extra reuse z.m+z.m < 2^8 := by
    change 5 + ((encList vectorEnc).encode (Dense.rows (0 : Dense.Mat 0 2))).length +
      2 + extra reuse 0 + 0 < 2^8
    rw [Dense.rows_length]
    cases reuse <;> decide
  have run := (verified rows reuse).executesSlice (a := z) (w := 8)
    (s := initial ((requestEnc rows).encode z)) ⟨rfl,initial_slice _,room⟩
    (by cases reuse <;> decide)
  have out : result rows z = (0,[]) := by simp [result,z,dotProduct]
  rw [out] at run
  exact run

end
end MatrixAlgorithms.Shared
