import Applications.Cut.Nonuniform.Reduction.Theory.Fast
import Applications.Cut.Nonuniform.Reduction.Theory.Mesh
import Algorithms.Matrix.RowMajor.Theory

/-! The mesh needs one ceiling. The maximum of the total quotients,
starting at zero, has the same ceiling as the largest rounded quotient. -/
namespace SC.MeshRAM
open Finset MatrixAlgorithms.Dense
variable {n : ℕ} (d : Fin n → Fin n → ℚ) (r : ℚ) (v : Fin n → ℚ)

def ratios (l : ℕ) : Finset ℚ :=
  insert 0 ((univ.filter fun i : Fin (n*n) => i.val < l).image
    fun i => r / d i.divNat i.modNat)

def peak (l : ℕ) : ℚ := (ratios d r l).max' (insert_nonempty ..)

theorem peak_zero : peak d r 0 = 0 := by simp [peak,ratios]

theorem peak_next (i : Fin (n*n)) :
    peak d r (i.val+1) = max (peak d r i.val) (r/d i.divNat i.modNat) := by
  have eq : (univ.filter fun j : Fin (n*n) => j.val < i.val+1) =
      insert i (univ.filter fun j => j.val < i.val) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
    omega
  have ne : (ratios d r i.val).Nonempty := insert_nonempty ..
  have step : ratios d r (i.val+1) = insert (r/d i.divNat i.modNat) (ratios d r i.val) := by
    rw [ratios,eq,image_insert,insert_comm]
    rfl
  simp only [peak,step,max'_insert _ _ ne,max_comm]

theorem mesh_eq : mesh d r = ⌈peak d r (n*n)⌉₊ + 1 := by
  rw [mesh]
  congr 1
  apply eq_of_forall_ge_iff
  intro l
  rw [Finset.sup_le_iff,Nat.ceil_le,peak,max'_le_iff]
  constructor
  · intro le t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact Nat.cast_nonneg _
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact Nat.ceil_le.mp (le (i.divNat,i.modNat) (mem_univ _))
  · intro le a _
    apply Nat.ceil_le.mpr
    apply le _ (mem_insert_of_mem ?_)
    let i := finProdFinEquiv a
    have eq : (i.divNat,i.modNat) = a := finProdFinEquiv.symm_apply_apply a
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,i.isLt⟩,
      congrArg (fun p : Fin n × Fin n => r/d p.1 p.2) eq⟩

def within (z : Fin n) (l : ℕ) : Finset (Fin n) :=
  univ.filter fun y => y.val < l ∧ d z y ≤ 4*r

theorem within_step (z y : Fin n) : within d r z (y.val+1) =
    if d z y ≤ 4*r then insert y (within d r z y.val) else within d r z y.val := by
  split
  · rename_i yes
    ext j
    by_cases hj : j = y
    · subst j; simp [within,yes]
    simp [within,hj]
    omega
  · rename_i no
    ext j
    by_cases hj : j = y
    · subst j; simp [within,no]
    simp [within]
    omega

theorem within_end (z : Fin n) : within d r z n = fastInner d z r := by simp [within,fastInner]

def positions (x : Fin n) := fastIndex d x r (mesh d r)
def means (z : Fin n) := rationalMean (fastInner d z r) v

def levels (x : Fin n) := univ.sup (fun z => Nat.clog 2 (positions d r x z))

theorem depth (x z : Fin n) : Nat.clog 2 (positions d r x z) ≤ levels d r x :=
  le_sup (f := fun z => Nat.clog 2 (positions d r x z)) (mem_univ _)

end SC.MeshRAM
