import Algorithms.Matrix.Freivalds.Supply
import Algorithms.Machine.Randomness.Sampling.Words.Shared

/-! Independent client of the packed source. Freivalds needs one bit
per cell, and may stop before reading all generated cells. -/
namespace MatrixAlgorithms.Freivalds
open Cslib GenericRAM GenericRAM.Algebraic RAMLib
open scoped ENNReal
noncomputable section
variable {n k w : ℕ} (A B C : Dense.Mat n n)

def front (k : ℕ) := prefixCells A B C k ++ [.inl (k*n)]

theorem discrete (src : Words.Source) (hw : WordRAM.logWidth 8 (n*n+n+k+k*n+1) ≤ w) :
    let p := (front A B C k).length
    let m := Words.run src w p (k*n) 1
    let tape := Words.bitList ∘ Words.observe p (k*n) 1
    m.IsQueryBounded (k*n) ∧ OracleComp.QueriesSatisfy (· = 1) m ∧
    (∀ cfg ∈ m.support, ∃ t j, cfg = .halted 0 t ∧
      ExecutesSlice (M := real) w (program.program 18)
        ⟨0,Words.shared (front A B C k) t⟩
        (encBool.encode (accepts A B C k (tape cfg))) j ∧
      j + Words.time src (k*n) 1 ≤ rounds A B C k (tape cfg) * fee n + 23 + 15*(k*n)) ∧
    (A * B = C → ∀ cfg, accepts A B C k (tape cfg) = true) ∧
    (A * B ≠ C → m.eval.map (accepts A B C k ∘ tape) true ≤ (1/2 : ℝ≥0∞)^k) := by
  intro p m tape
  have wide := (space_of_width hw).2
  have size : p + k*n < 2^w := by
    unfold p front prefixCells
    simp only [List.length_append,List.length_cons,List.length_nil,cells_length,stride]
    rw [Nat.mul_add,mul_one]
    omega
  have two : WordRAM.Fits w (2^1) := by unfold WordRAM.Fits; omega
  obtain ⟨count,queries,post,_⟩ := Words.supply src size two
  refine ⟨?_,?_,?_,fun eq cfg => complete A B C eq k _,?_⟩
  · cases src <;> simpa [Words.queries,Words.calls] using count
  · cases src <;> exact queries
  · intro cfg hc
    obtain ⟨t,rfl,done⟩ := post cfg hc
    let l := Words.bitList (Words.words p (k*n) 1 t)
    have len : l.length = k*n := List.length_ofFn
    let x : Input := ⟨n,k,A,B,C,l,len.ge⟩
    have data := Words.bit_slice (r := 24) _ done
    have width : WordRAM.logWidth 8 (volume x) ≤ w := by simp only [volume,x,len,hw]
    have ready' : ready w x (Words.shared (front A B C k) t) := by
      refine ⟨rfl,?_,(init width).2.2⟩
      change OutputsSlice _ _ (.inl n :: .inl k :: (Operator.rows.cells A ++
        (Operator.rows.cells B ++ (Operator.rows.cells C ++
          (encList encBool : ValueEncoding real (List Bool)).encode l))))
      have encB : (encBool (K := ℝ) (less := fun a b => some (decide (a < b)))).encode =
          (fun b => [.inl b.toNat]) := funext encBool_encode
      rw [encList_encode,len,encB,← List.map_eq_flatMap]
      simpa only [l,p,Words.bitList,List.map_ofFn,front,prefixCells,List.cons_append,
        List.append_assoc,List.nil_append,Function.comp_def] using data
    obtain ⟨_,⟨j,time,run⟩,out,_⟩ := measured ready'
    have pc := lt_of_lt_of_le (by decide : program.size < 2^8)
      (Nat.pow_le_pow_right (by decide) (space_of_width hw).1)
    refine ⟨_,j+1,rfl,out.halt run pc,?_⟩
    change j+1+Words.time src (k*n) 1 ≤ used x * fee n+23+15*(k*n)
    change j ≤ used x * fee n + 19 at time
    cases src <;> norm_num [Words.time,Words.per] <;> omega
  intro ne
  have e := sound A B C ne (Words.fair src size two) (le_refl (k*n))
  rw [ProbComp.eval_map,PMF.map_comp] at e
  exact e

end
end MatrixAlgorithms.Freivalds
