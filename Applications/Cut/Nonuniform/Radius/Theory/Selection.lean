import Applications.Cut.Nonuniform.Embedding.Theory.Scales
import Algorithms.Matrix.RowMajor.Theory

/-! Recover the greedy order by repeated minima on the unsorted array,
without listing all positive distances or sorting duplicates. -/
namespace SC.Radii
open Finset MatrixAlgorithms.Dense

variable {n i : ℕ} {d : Fin n → Fin n → ℚ} {lo : ℚ}

def atRank (d : Fin n → Fin n → ℚ) :=
  (rationalScales d).orderEmbOfFin rfl

def Cursor (d : Fin n → Fin n → ℚ) (i : ℕ) (lo : ℚ) : Prop :=
  (i = 0 ∧ lo = 0) ∨ ∃ u : Fin (rationalScales d).card, i = u.val+1 ∧ lo = 8*atRank d u

def value (d : Fin n → Fin n → ℚ) (u : Fin (n*n)) := d u.divNat u.modNat / 4096

def options (d : Fin n → Fin n → ℚ) (lo : ℚ) (j : ℕ) :=
  (((univ.filter fun u : Fin (n*n) => u.val < j).image (value d)).filter
    fun q => 0 < q ∧ lo ≤ q)

def best (S : Finset ℚ) := if h : S.Nonempty then S.min' h else 0

def select (lo old q : ℚ) :=
  if 0 < q then
    if q < lo then old else if 0 < old then min old q else q
  else old

theorem step (u : Fin (n*n)) :
    best (options d lo (u.val+1)) = select lo (best (options d lo u.val)) (value d u) := by
  have eq : (univ.filter fun j : Fin (n*n) => j.val < u.val+1) =
      insert u (univ.filter fun j => j.val < u.val) := by
    ext j
    simp only [mem_insert,mem_filter,mem_univ,true_and,Fin.ext_iff]
    omega
  have e : options d lo (u.val+1) = if 0 < value d u ∧ lo ≤ value d u then
      insert (value d u) (options d lo u.val) else options d lo u.val := by
    rw [options,eq,image_insert,filter_insert]; rfl
  rw [e,select]
  by_cases pos : 0 < value d u
  · rw [ite_eq_left pos]
    by_cases low : value d u < lo
    · simp [low,not_le.mpr low]
    rw [ite_eq_right low,ite_eq_left ⟨pos,le_of_not_gt low⟩]
    by_cases h : (options d lo u.val).Nonempty
    · have hp := (mem_filter.mp (min'_mem (options d lo u.val) h)).2.1
      simp [best,h,hp,min_comm]
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp [best]
  · simp [pos]

theorem rank_pos (u : Fin (rationalScales d).card) : 0 < atRank d u :=
  (rationalScales_greedy d).1 _ (orderEmbOfFin_mem _ _ u)

theorem mem_full (q : ℚ) :
    q ∈ options d lo (n*n) ↔ (∃ x y, d x y / 4096 = q) ∧ 0 < q ∧ lo ≤ q := by
  rw [options,mem_filter,mem_image]
  refine and_congr_left' ⟨?_,?_⟩
  · rintro ⟨u,_,rfl⟩
    exact ⟨_,_,rfl⟩
  · rintro ⟨x,y,h⟩
    refine ⟨finProdFinEquiv (x,y),by simp,?_⟩
    exact (congrArg (fun a : ℚ => a / 4096) (flat_apply (Matrix.of d) x y)).trans h

theorem lower (h : Cursor d i lo) (q : ℚ) (hq : q ∈ options d lo (n*n)) :
    ∃ u : Fin (rationalScales d).card, i ≤ u.val ∧ atRank d u ≤ q := by
  obtain ⟨⟨x,y,rfl⟩,pos,le⟩ := (mem_full _).mp hq
  obtain ⟨r,hr,lt,upper⟩ := (rationalScales_greedy d).2.2.1 x y (by linarith)
  obtain ⟨u,hu⟩ := (rationalScales d).orderIsoOfFin rfl |>.surjective ⟨r,hr⟩
  have eq : atRank d u = r := congrArg Subtype.val hu
  refine ⟨u,?_,eq.trans_le upper⟩
  rcases h with ⟨rfl,_⟩|⟨j,rfl,rfl⟩
  · exact Nat.zero_le _
  · have l : atRank d j < atRank d u := by rw [eq]; linarith
    exact (atRank d).lt_iff_lt.mp l

theorem first (h : Cursor d i lo) (hi : i < (rationalScales d).card) :
    best (options d lo (n*n)) = atRank d ⟨i,hi⟩ := by
  let u : Fin (rationalScales d).card := ⟨i,hi⟩
  have mem : atRank d u ∈ rationalScales d := orderEmbOfFin_mem _ _ _
  have ok : atRank d u ∈ options d lo (n*n) := by
    refine (mem_full _).mpr ⟨(rationalScales_greedy d).2.1 _ mem,rank_pos u,?_⟩
    rcases h with ⟨_,rfl⟩|⟨j,e,rfl⟩
    · exact (rank_pos _).le
    · exact (rationalScales_greedy d).2.2.2 _ (orderEmbOfFin_mem _ _ j) _ mem
        ((atRank d).strictMono (show j < u by change j.val < i; omega))
  have ne : (options d lo (n*n)).Nonempty := ⟨_,ok⟩
  rw [best,dite_eq_left ne]
  apply le_antisymm (min'_le _ _ ok)
  obtain ⟨v,hv,le⟩ := lower h _ (min'_mem _ ne)
  exact ((atRank d).monotone (show u ≤ v from hv)).trans le

theorem last (h : Cursor d (rationalScales d).card lo) :
    best (options d lo (n*n)) = 0 := by
  rw [best]
  split
  · rename_i ne
    obtain ⟨u,bad,_⟩ := lower h _ (min'_mem _ ne)
    exact (u.isLt.not_ge bad).elim
  · rfl

end SC.Radii
