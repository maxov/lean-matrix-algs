import Algorithms.Laplacian.Schur.Coalesce.Theory.Basic

namespace GraphAlgorithms.Coalesce
open MatrixAlgorithms GraphAlgorithms.Elim
noncomputable section
variable {n m : ℕ}

open Finset

theorem length (v : Vec (n*n)) :
    (edges v).length = ∑ i : Fin (n*n), (emit v i).length := by
  rw [edges,Fin.sum_univ_def]
  generalize List.finRange (n*n) = l
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem length_le (G : Graph n m) : (edges (totals G)).length ≤ m := by
  rw [length]
  calc
    _ ≤ ∑ i, ∑ e, if i = key G e then 1 else 0 := by
      apply sum_le_sum
      intro i _
      unfold emit
      split
      · rename_i h
        have existsEdge : ∃ e, i = key G e := by
          by_contra! ne
          exact h.2.ne' (by simp [totals,Graph.gather,ne])
        obtain ⟨e,eq⟩ := existsEdge
        exact (show 1 ≤ (if i = key G e then 1 else 0) by simp [eq]).trans
          (single_le_sum (f := fun j => if i = key G j then 1 else 0)
            (fun _ _ => Nat.zero_le _) (mem_univ e))
      exact Nat.zero_le _
    _ = _ := by rw [sum_comm]; simp

theorem pairs (n : ℕ) :
    (∑ i : Fin (n*n), if i.divNat < i.modNat then 1 else 0 : ℕ) * 2 = n*(n-1) := by
  rw [← Equiv.sum_comp (finProdFinEquiv (m := n) (n := n))]
  have h (i : Fin n × Fin n) : ((finProdFinEquiv i).divNat,(finProdFinEquiv i).modNat) = i :=
    finProdFinEquiv.symm_apply_apply _
  simp only [Fintype.sum_prod_type,fun i => (Prod.mk.inj (h i)).1,fun i => (Prod.mk.inj (h i)).2]
  rw [Nat.mul_two,sum_comm (s := univ) (t := univ)]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  have step (i : Fin n) : (∑ j : Fin n, if j < i then 1 else 0 : ℕ) +
      (∑ j : Fin n, if i < j then 1 else 0 : ℕ) = n-1 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ j : Fin n, if j ≠ i then 1 else 0 := by
        apply sum_congr rfl
        intro j _
        split_ifs <;> omega
      _ = _ := by rw [← sum_filter,filter_ne']; simp [card_erase_of_mem]
  simp only [step]
  simp

theorem simple_bound (v : Vec (n*n)) : (edges v).length ≤ n*(n-1)/2 := by
  rw [length,Nat.le_div_iff_mul_le (by decide),← pairs]
  apply Nat.mul_le_mul_right
  apply sum_le_sum
  intro i _
  unfold emit
  split_ifs <;> simp_all

def cap (n m : ℕ) := min m (n*(n-1)/2)

theorem spec (G : Graph n m) {ε : ℝ} (nn : 0 ≤ ε) :
    G.Sparsifies (result G) (cap n m) ε :=
  G.sparsifies_of_exact (energy G) (le_min (length_le G) (simple_bound _)) nn

end
end GraphAlgorithms.Coalesce
