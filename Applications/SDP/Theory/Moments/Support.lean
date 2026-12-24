import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.List.Dedup

/-! Squarefree monomials on signs. Multiplication cancels repeated variables,
so the support of a product is the symmetric difference. The empty product
is a fixed constant and is never a free moment. -/
namespace MatrixAlgorithms.SDP.Moments
open scoped symmDiff
variable {n : ℕ}

abbrev Supports (n : ℕ) := List (Finset (Fin n))

def products (s : Supports n) : Supports n :=
  ((s.flatMap fun a => s.map fun b => a ∆ b).filter fun t => decide (t ≠ ∅)).dedup

theorem mem_products {s : Supports n} {t : Finset (Fin n)} :
    t ∈ products s ↔ (∃ a ∈ s, ∃ b ∈ s, a ∆ b = t) ∧ t ≠ ∅ := by
  simp [products]

theorem mem_product {s : Supports n} (k : Fin (products s).length) :
    (∃ i j, s.get i ∆ s.get j = (products s).get k) ∧ (products s).get k ≠ ∅ := by
  obtain ⟨⟨a,ha,b,hb,eq⟩,ne⟩ := mem_products.mp ((products s).get_mem k)
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hb
  exact ⟨⟨i,j,eq⟩,ne⟩

theorem products_nodup (s : Supports n) : (products s).Nodup := List.nodup_dedup _

/-- Enumerate exactly the squarefree supports of order at most k. -/
def level (n : ℕ) : ℕ → Supports n
  | 0 => [∅]
  | k+1 =>
    let s := level n k
    (s ++ s.flatMap fun a => List.ofFn fun i => insert i a).dedup

theorem level_nodup (n k : ℕ) : (level n k).Nodup := by
  cases k with
  | zero => simp [level]
  | succ k => exact List.nodup_dedup _

@[simp] theorem mem_level {t : Finset (Fin n)} {k : ℕ} : t ∈ level n k ↔ t.card ≤ k := by
  induction k generalizing t with
  | zero => simp [level]
  | succ k ih =>
    simp only [level, List.mem_dedup, List.mem_append, List.mem_flatMap, List.mem_ofFn, ih]
    constructor
    · rintro (h | ⟨a,h,i,rfl⟩)
      · omega
      · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ h)
    intro h
    by_cases le : t.card ≤ k
    · exact .inl le
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < t.card by omega)
    exact .inr ⟨t.erase i,by rw [Finset.card_erase_of_mem hi]; omega,i,
      Finset.insert_erase hi⟩

/-- The full level exposes exactly the nonconstant monomials of degree ≤ 2k. -/
@[simp] theorem mem_products_level {t : Finset (Fin n)} {k : ℕ} :
    t ∈ products (level n k) ↔ t.card ≤ 2*k ∧ t ≠ ∅ := by
  rw [mem_products]
  simp only [mem_level]
  refine and_congr_left' ?_
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact (Finset.card_le_card Finset.symmDiff_subset_union).trans
      ((Finset.card_union_le a b).trans (by omega))
  intro ht
  obtain ⟨a,ha,eq⟩ := Finset.exists_subset_card_eq (min_le_right k t.card)
  refine ⟨a,by omega,t \ a,by rw [Finset.card_sdiff_of_subset ha]; omega,?_⟩
  rw [Finset.symmDiff_eq_union (by exact Finset.disjoint_sdiff), Finset.union_sdiff_of_subset ha]

theorem level_count (n k : ℕ) :
    (level n k).length ≤ ∑ i ∈ Finset.range (k+1), n.choose i := by
  rw [← List.toFinset_card_of_nodup (level_nodup n k)]
  let layer := fun i => Finset.powersetCard i (Finset.univ : Finset (Fin n))
  have sub : (level n k).toFinset ⊆ (Finset.range (k+1)).biUnion layer := by
    intro t ht
    have h := mem_level.mp (List.mem_toFinset.mp ht)
    exact Finset.mem_biUnion.mpr ⟨t.card,Finset.mem_range.mpr (by omega),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩⟩
  apply (Finset.card_le_card sub).trans
  simpa [layer] using Finset.card_biUnion_le (s := Finset.range (k+1)) (t := layer)

theorem level_bound (n k : ℕ) : (level n k).length ≤ (n+1)^k := by
  apply (level_count n k).trans
  rw [add_pow]
  apply Finset.sum_le_sum
  intro i hi
  have le : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [one_pow, mul_one]
  exact (Nat.choose_le_pow n i).trans (Nat.le_mul_of_pos_right _ (Nat.choose_pos le))

theorem product_count (n k : ℕ) :
    (products (level n k)).length + 1 ≤ (n+1)^(2*k) := by
  have sub : (products (level n k)).toFinset ⊂ (level n (2*k)).toFinset := by
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨∅,by simp,by simp⟩
    exact fun t ht => by simpa using (mem_products_level.mp (List.mem_toFinset.mp ht)).1
  have h := Finset.card_lt_card sub
  rw [List.toFinset_card_of_nodup (products_nodup _),
    List.toFinset_card_of_nodup (level_nodup _ _)] at h
  exact h.trans_le (level_bound n (2*k))

end MatrixAlgorithms.SDP.Moments
