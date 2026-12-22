import Algorithms.Laplacian.Sampling.Quantile.Theory.Basic

/-! A table of equally spaced cumulative-weight thresholds. Each lookup
checks the last interval of its bucket before scanning from the first.
A skipped endpoint can be charged only to outcomes of total mass at most
1/n, even for adversarial representatives of the probability bins. -/
namespace GraphAlgorithms.Quantile
open MatrixAlgorithms (Vec)
open Finset Elim
noncomputable section
variable {n : ℕ} (w : Vec n) (hw : ∀ i, 0 < w i)

def width := cum w n / n

def nearby (j i : Fin n) : Prop :=
  j < i ∧ cum w (i.val+1) ≤ cum w (j.val+1) + width w

open Classical in
def skips (i : Fin n) := (univ.filter fun j => nearby w j i).card

open Classical
include hw
private theorem covered (j : Fin n) :
    ∑ i, (if nearby w j i then w i else 0) ≤ width w := by
  classical
  let S := univ.filter fun i => nearby w j i
  have pos : 0 < cum w n := by
    rw [last]
    exact CliqueSample.total_pos _ (Nat.zero_lt_of_lt j.isLt) hw
  by_cases h : S.Nonempty
  · let k := S.max' h
    have le : nearby w j k := (mem_filter.mp (S.max'_mem h)).2
    refine le_trans (b := cum w (k.val+1) - cum w (j.val+1)) ?_ (by linarith [le.2])
    unfold cum
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    have jk := le.1
    by_cases hi : nearby w j i
    · have ik : i ≤ k := Finset.le_max' S i (mem_filter.mpr ⟨mem_univ i,hi⟩)
      have ji := hi.1
      rw [ite_eq_left hi,ite_eq_left (by omega),ite_eq_right (by omega),sub_zero]
    rw [ite_eq_right hi]
    split_ifs <;> first | omega | simp [le_of_lt (hw i)]
  rw [← sum_filter]
  change ∑ i ∈ S, w i ≤ width w
  rw [show S = ∅ from not_nonempty_iff_eq_empty.mp h,sum_empty]
  unfold width
  positivity

theorem expected_skips (hn : 0 < n) :
    ∑ i, w i / CliqueSample.total w * (skips w i : ℝ) ≤ 1 := by
  classical
  have pos := CliqueSample.total_pos _ hn hw
  simp_rw [div_mul_eq_mul_div,div_eq_mul_inv]
  rw [← sum_mul,← div_eq_mul_inv,div_le_iff₀ pos,one_mul]
  have eq (i : Fin n) : w i * (skips w i : ℝ) = ∑ j, if nearby w j i then w i else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  simp_rw [eq]
  rw [sum_comm]
  refine (sum_le_sum (fun j _ => covered w hw j)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,width,last,mul_div_cancel₀]
  exact_mod_cast hn.ne'

def scanCost (t : Tape n) := ∑ j, skips w (t j).1

theorem batch_mean :
    ∑ t, prob w t * (scanCost w t : ℝ) ≤ n := by
  have single (j : Fin n) :
      ∑ t, prob w t * (skips w (t j).1 : ℝ) ≤ 1 := by
    have hn := Nat.zero_lt_of_lt j.isLt
    rw [one_draw w hw (fun p => (skips w p.1 : ℝ)) j]
    refine le_trans (sum_le_sum ?_) (expected_skips w hw hn)
    intro i _
    simp only [CliqueSample.mass,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by
      rw [← mul_assoc,mul_div_cancel₀ _ (by exact_mod_cast hn.ne')])
  simp only [scanCost,Nat.cast_sum,mul_sum]
  rw [sum_comm]
  exact (sum_le_sum fun j _ => single j).trans_eq (by simp)


omit hw in
private theorem exists_start (b : ℕ) :
    ∃ j, j = n ∨ (b:ℝ) * width w < cum w (j+1) := ⟨n,.inl rfl⟩

/-- The first interval at the left boundary of bucket b. The sentinel
at the right edge of the table is n. -/
def start (b : ℕ) := Nat.find (exists_start w b)

omit hw in
theorem start_le (b : ℕ) : start w b ≤ n :=
  Nat.find_min' (exists_start w b) (.inl rfl)

theorem start_iff (b : ℕ) (j : Fin n) :
    start w b ≤ j.val ↔ (b:ℝ) * width w < cum w (j.val+1) := by
  constructor
  · intro h
    have ok : start w b = n ∨ (b:ℝ) * width w < cum w (start w b+1) :=
      Nat.find_spec (exists_start w b)
    exact (ok.resolve_left (by omega)).trans_le (mono w hw (by omega))
  intro h
  exact Nat.find_min' (exists_start w b) (.inr h)

theorem start_mono : Monotone (start w) := by
  intro a b h
  by_cases hb : start w b = n
  · rw [hb]
    exact start_le _ _
  let j : Fin n := ⟨start w b,lt_of_le_of_ne (start_le w b) hb⟩
  have pos : 0 < cum w n := by
    rw [last]
    exact CliqueSample.total_pos _ (Nat.zero_lt_of_lt j.isLt) hw
  exact (start_iff w hw a j).mpr ((mul_le_mul_of_nonneg_right
    (by exact_mod_cast h : (a:ℝ) ≤ b) (by unfold width; positivity : 0 ≤ width w)).trans_lt
      ((start_iff w hw b j).mp le_rfl))

theorem start_at_end : start w n = n := by
  refine le_antisymm (start_le _ _) (le_of_not_gt fun h => ?_)
  let i : Fin n := ⟨_,h⟩
  have lt := (start_iff w hw n i).mp le_rfl
  have hn := Nat.zero_lt_of_lt h
  rw [width,mul_div_cancel₀ _ (by exact_mod_cast hn.ne')] at lt
  exact lt.not_ge (mono w hw i.isLt)

theorem locate {u : ℝ} {i : Fin n} {b : ℕ} (bin : InBin w u i)
    (lo : (b:ℝ) ≤ u*n) (hi : u*n < (b:ℝ)+1) :
    start w b ≤ i.val ∧ i.val ≤ start w (b+1) ∧
      (i.val < start w (b+1) → i.val - start w b ≤ skips w i) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have pos : 0 < cum w n := by
    rw [last]
    exact CliqueSample.total_pos _ (Nat.zero_lt_of_lt i.isLt) hw
  have hwid : 0 < width w := div_pos pos hn
  have id : u*n * width w = u*cum w n := by rw [width,mul_assoc,mul_div_cancel₀ _ hn.ne']
  have left := mul_le_mul_of_nonneg_right lo hwid.le
  have right := mul_lt_mul_of_pos_right hi hwid
  rw [id] at left right
  have first := (start_iff w hw b i).mpr (left.trans_lt bin.2)
  refine ⟨first,?_,?_⟩
  · by_contra! bad
    let j : Fin n := ⟨_,bad.trans i.isLt⟩
    have le := (start_iff w hw (b+1) j).mp le_rfl
    push_cast at le
    exact right.not_ge ((le.trans_le (mono w hw (show j.val+1 ≤ i.val from bad))).le.trans bin.1)
  intro lt
  have le := le_of_not_gt (mt (start_iff w hw (b+1) i).mpr lt.not_ge)
  push_cast at le
  let S := univ.filter fun j : Fin n => nearby w j i
  let f (j : Fin (i.val - start w b)) : Fin n := ⟨start w b + j.val,by omega⟩
  have bound : univ.image f ⊆ S := by
    intro j hj
    obtain ⟨l,_,rfl⟩ := mem_image.mp hj
    refine mem_filter.mpr ⟨mem_univ _,by change start w b + l.val < i.val; omega,?_⟩
    have z := (start_iff w hw b (f l)).mp (Nat.le_add_right _ _)
    linarith only [le,z]
  have inj : Function.Injective f := fun a b eq => Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
  simpa [card_image_of_injective _ inj,S,skips] using card_le_card bound

end
end GraphAlgorithms.Quantile
