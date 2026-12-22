import Algorithms.Laplacian.Sampling.Clique.Theory.Batch

/-! Inverse CDF on the half-open unit interval. Cumulative weights
are computed by a left-to-right scan, including the initial zero. -/
namespace GraphAlgorithms.Quantile
open MatrixAlgorithms (Vec)
noncomputable section
open Finset
variable {n : ℕ}

def cum (w : Vec n) (j : ℕ) : ℝ := ∑ i : Fin n, if i.val < j then w i else 0

theorem first (w : Vec n) : cum w 0 = 0 := by simp [cum]
theorem last (w : Vec n) : cum w n = GraphAlgorithms.CliqueSample.total w := by
  simp [cum,GraphAlgorithms.CliqueSample.total]

theorem succ (w : Vec n) (i : Fin n) :
    cum w (i.val+1) = cum w i.val + w i := by
  have eq (j : Fin n) : (if j.val < i.val+1 then w j else 0) =
      (if j.val < i.val then w j else 0) + (if j = i then w j else 0) := by
    split_ifs <;> first | omega | simp
  simp only [cum,eq,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

theorem mono (w : Vec n) (hw : ∀ i, 0 < w i) : Monotone (cum w) := by
  intro i j le
  apply sum_le_sum
  intro a _
  split_ifs <;> first | exact le_rfl | exact (hw _).le | omega

def InBin (w : Vec n) (u : ℝ) (i : Fin n) :=
  cum w i.val ≤ u * cum w n ∧ u * cum w n < cum w (i.val + 1)

theorem exists_bin (w : Vec n) (hw : ∀ i, 0 < w i) (u : ℝ) (hu : u ∈ Set.Ico 0 1)
    (hn : 0 < n) : ∃ i, InBin w u i := by
  have pos : 0 < cum w n := by rw [last]; exact GraphAlgorithms.CliqueSample.total_pos _ hn hw
  have h : ∃ j, u * cum w n < cum w j := ⟨n,mul_lt_of_lt_one_left pos hu.2⟩
  let j := Nat.find h
  have high : u * cum w n < cum w j := Nat.find_spec h
  have le : j ≤ n := Nat.find_min' h (mul_lt_of_lt_one_left pos hu.2)
  have nz : j ≠ 0 := by
    intro z
    rw [z,first] at high
    exact high.not_ge (mul_nonneg hu.1 pos.le)
  refine ⟨⟨j-1,by omega⟩,not_lt.mp (Nat.find_min h (show j-1 < j by omega)),?_⟩
  simpa only [show j-1+1 = j by omega] using high

theorem cut (w : Vec n) (hw : ∀ i, 0 < w i) {u : ℝ} {i : Fin n} (h : InBin w u i)
    (m : ℕ) : u * cum w n < cum w (m+1) ↔ i.val ≤ m := by
  constructor
  · intro lt
    by_contra bad
    exact lt.not_ge ((mono w hw (by omega : m+1 ≤ i.val)).trans h.1)
  exact fun le => h.2.trans_le (mono w hw (by omega))

structure Input where
  n : ℕ
  w : Vec n
  u : Vec n
  v : Vec n
  pos : ∀ i, 0 < w i
  hu : ∀ i, u i ∈ Set.Ico 0 1
  hv : ∀ i, v i ∈ Set.Ico 0 1

namespace Input
variable (a : Input)
def weight (b : Bool) : Vec a.n := if b then (fun _ => 1) else a.w
def tape (b : Bool) : Vec a.n := if b then a.v else a.u
theorem positive (b : Bool) : ∀ i, 0 < a.weight b i := by
  cases b
  · exact a.pos
  exact fun _ => one_pos
theorem unit (b : Bool) (i : Fin a.n) : a.tape b i ∈ Set.Ico 0 1 := by
  cases b
  · exact a.hu i
  exact a.hv i

def pick (b : Bool) (i : Fin a.n) :=
  (exists_bin _ (a.positive b) _ (a.unit b i) (Nat.zero_lt_of_lt i.isLt)).choose

theorem pick_spec (b : Bool) (i : Fin a.n) :
    InBin (a.weight b) (a.tape b i) (a.pick b i) :=
  (exists_bin _ (a.positive b) _ (a.unit b i) (Nat.zero_lt_of_lt i.isLt)).choose_spec

theorem pick_iff (b : Bool) (i j : Fin a.n) :
    a.pick b i = j ↔ InBin (a.weight b) (a.tape b i) j := by
  refine ⟨fun e => e ▸ a.pick_spec b i,fun h => Fin.ext ?_⟩
  exact le_antisymm ((cut _ (a.positive b) (a.pick_spec b i) _).mp h.2)
    ((cut _ (a.positive b) h _).mp (a.pick_spec b i).2)

def pairs : Elim.Tape a.n := fun i => (a.pick false i,a.pick true i)
end Input

end
end GraphAlgorithms.Quantile
