import Applications.Cut.Nonuniform.Grid.Theory.Price

/-! At each entry index, scan for the next event and the range of means
already present. Initialize the range with the current vertex, so there is
no sentinel or nonemptiness test. -/
namespace SC.Compressed
open Finset

structure Stats where
  stop : ℚ
  high : ℚ
  low : ℚ
  ties : ℚ

def includeVertex (a : Stats) (t y x : ℚ) : Stats :=
  if t < y then {a with stop := min y a.stop}
  else ⟨a.stop,max x a.high,min x a.low,if y < t then a.ties else a.ties+1⟩

variable {n : ℕ} (k : Fin n → ℕ) (m : ℕ) (X : Fin n → ℚ) (i : Fin n)

def stats (T : Finset (Fin n)) : Stats :=
  let L := insert i (T.filter fun j => k j ≤ k i)
  let R := insert m ((T.filter fun j => k i < k j).image k)
  ⟨(R.min' (insert_nonempty ..) : ℚ),L.sup' (insert_nonempty ..) X,
    L.inf' (insert_nonempty ..) X,(T.filter fun j => k j = k i).card⟩

def seen (n z : ℕ) : Finset (Fin n) := univ.filter fun j => j.val < z

theorem init : stats k m X i (seen n 0) = ⟨m,X i,X i,0⟩ := by
  simp [stats,seen]

theorem add (j : Fin n) :
    stats k m X i (seen n (j.val+1)) =
      includeVertex (stats k m X i (seen n j.val)) (k i) (k j) (X j) := by
  have eq : seen n (j.val+1) = insert j (seen n j.val) := by
    ext l
    simp only [seen,mem_insert,mem_filter,mem_univ,true_and,Fin.ext_iff]
    omega
  let T := seen n j.val
  have no : j ∉ T.filter (fun l => k l = k i) := by simp [T,seen]
  have ne : (insert i (T.filter (fun l => k l ≤ k i))).Nonempty := insert_nonempty ..
  have nr : (insert m ((T.filter fun l => k i < k l).image k)).Nonempty := insert_nonempty ..
  rw [eq]
  change stats k m X i (insert j T) = includeVertex (stats k m X i T) _ _ _
  unfold stats includeVertex
  simp only [filter_insert,Nat.cast_lt]
  by_cases gt : k i < k j
  · simp only [gt,gt.not_ge,gt.ne',ite_false,ite_true,image_insert,insert_comm m (k j),
      min'_insert _ _ nr,Nat.cast_min]
  simp only [gt,not_lt.mp gt,ite_false,ite_true,insert_comm i j,sup'_insert ne X,inf'_insert ne X]
  by_cases lt : k j < k i
  · simp [lt,lt.ne]
  · have e := le_antisymm (not_lt.mp gt) (not_lt.mp lt)
    simp only [ite_eq_left e,ite_eq_right lt,card_insert_of_notMem no,Nat.cast_add,Nat.cast_one]

def term (a : Stats) (r t : ℚ) :=
  if t < r then (a.stop - t) / r * ((a.high + a.low) / 2) / a.ties else 0

theorem done : term (stats k m X i (seen n n)) m (k i) = price k m X i := by
  have all : seen n n = univ := by simp [seen]
  have low : insert i (univ.filter fun j => k j ≤ k i) = gridSet k (k i) :=
    insert_eq_of_mem (mem_filter.mpr ⟨mem_univ _,le_rfl⟩)
  have high : (univ.filter fun j => k i < k j) = (gridSet k (k i))ᶜ := by
    ext j
    simp
  have ne : (gridSet k (k i)).Nonempty := ⟨i,mem_gridSet.mpr le_rfl⟩
  rw [all,term,price]
  simp only [Nat.cast_lt]
  split
  · rename_i yes
    dsimp only [stats]
    rw [rationalMidpoint,dite_eq_left ne,Nat.cast_sub (stop_ge k m i yes)]
    simp only [gridStop,high,count,low]
  rfl

end SC.Compressed
