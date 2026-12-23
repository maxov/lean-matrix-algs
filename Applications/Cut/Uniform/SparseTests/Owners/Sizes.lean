import Applications.Cut.Uniform.SparseTests.Owners.Work
import Algorithms.Matrix.Indexed.Reduce

/-! Counting all nonempty labels in a flattened owner table recovers
the cardinality of each listed side, even if two levels agree. -/
noncomputable section
namespace UniformCut.SparseTests.Owners
open MatrixAlgorithms MatrixAlgorithms.Kernel Sides
variable {n m k q : ℕ} {test : Fin q → Side ℝ (List.finRange n)}
    {f : Fin k → Fin n → Option (Fin q)}
    {is : List (Fin q)} {ls : List (Fin k)}

def sizes (f : Fin k → Fin n → Option (Fin q)) : Vec q :=
  fun i => frequency (flat f) i.castSucc

theorem sizes_eq (lay : Layout (List.finRange n) is test ls f) (i : Fin q) :
    sizes f i = count ℝ (test i).val := by
  obtain ⟨level,part⟩ := lay.parts
  have eq (l : Fin k) (v : Fin n) :
      i.castSucc = flat f (finProdFinEquiv (l,v)) ↔ level i = l ∧ v ∈ (test i).val := by
    rw [get_flat,← part]
    exact (inject.eq_iff (a := some i) (b := f l v)).trans eq_comm
  unfold sizes frequency scattered
  rw [Pi.zero_apply,zero_add,← (finProdFinEquiv (m := k) (n := n)).sum_comp,
    Fintype.sum_prod_type,Finset.sum_comm]
  simp only [eq,ite_and,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  have set : Finset.univ.filter (fun v => v ∈ (test i).val) = (test i).val.toFinset := by
    ext; simp
  simp [Finset.sum_boole,set,List.toFinset_card_of_nodup (test i).property.1,
    count,RealCut.count_list]

def balances (n : ℕ) (x : Vec q) : Vec q := fun i => min (x i) (n - x i)

theorem balances_eq (lay : Layout (List.finRange n) is test ls f) (i : Fin q) :
    balances n (sizes f) i = bal ℝ (List.finRange n) (test i).val := by
  simp only [balances,sizes_eq lay,bal,count,RealCut.count_list,List.length_finRange,min_def]

end UniformCut.SparseTests.Owners
