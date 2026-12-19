import RealRAM.Bilinear

namespace RealRAM.Bilinear
open Matrix Finset
noncomputable section

/-- Address j + c*i uses the inner and outer counter. No integer division. -/
def accumulate : Cmd 2 :=
  .store 3 (.index 1) (.add (.load 3 (.index 1))
    (.mul (.load 0 (.add (.index 0) (.mul (.load 0 (.lit 1)) (.index 1))))
      (.load 1 (.index 0))))

def row : Cmd 1 :=
  .store 3 (.index 0) .zero ;; .forRange (.load 0 (.lit 1)) accumulate

def denseProgram : Program := .forRange (.load 0 (.lit 0)) row

def denseCost (a : Input Dense.Mat) := 3 + a.rows * (3 + (3 + a.cols * 17) + 2)

private def rowsDone (a : Input Dense.Mat) (s : Memory) (k : ℕ) (t : Memory) :=
  ScalarFrame 3 s t ∧ ∀ j : Fin a.rows, j.val < k → t.scalar 3 j = (a.data *ᵥ a.x) j

private theorem row_spec (a : Input Dense.Mat) (s : Memory) (hs : (inputs dense).holds a s)
    (i : Fin a.rows) :
    Hoare row (rowsDone a s i) (rowsDone a s (i.val+1))
      (3 + (3 + a.cols * 17)) (push i emptyEnv) := by
  let w : Vec a.cols := fun j => a.data i j * a.x j
  let I : ℕ → Assertion := fun k t =>
    rowsDone a s i t ∧ t.scalar 3 i = ∑ j ∈ range k, pad w j
  have init : Hoare (ext := false) (.store 3 (.index 0) .zero)
      (rowsDone a s i) (I 0) 3 (push i emptyEnv) := by
    rintro t ⟨f,h⟩
    refine ⟨?_, le_rfl⟩
    change I 0 (t.write 3 i 0)
    refine ⟨⟨f.write _ _,fun j hj => ?_⟩, by simp⟩
    rw [read_write, if_neg (ne_of_lt hj), h j hj]
  apply init.seq
  apply (Hoare.loop_const (p := accumulate) (e := push i emptyEnv) (P := I 0)
    (.load 0 (.lit 1)) a.cols I 15 ?_ ?_).post
  · rintro t ⟨⟨f,h⟩,sum⟩
    refine ⟨f,fun j hj => ?_⟩
    by_cases e : j.val = i.val
    · have eq := Fin.ext e
      subst j
      rw [sum, sum_range]
      simp only [pad_val]
      rfl
    exact h j (by omega)
  · intro t ht
    exact ⟨(congrFun (congrFun ht.1.1.nat 0) 1).trans hs.2.1, ht⟩
  · rintro k hk t ⟨⟨f,h⟩,sum⟩
    let j : Fin a.cols := ⟨k,hk⟩
    let v := t.scalar 3 i + t.scalar 0 (k + t.nat 0 1 * i.val) * t.scalar 1 k
    refine ⟨?_, le_rfl⟩
    change I (k+1) (t.write 3 i v)
    refine ⟨⟨f.write _ _,fun l hl => ?_⟩, ?_⟩
    · rw [read_write, if_neg (ne_of_lt hl), h l hl]
    rw [read_write, if_pos rfl, sum_range_succ]
    have mat : Holds 0 (Dense.flat a.data) s := hs.2.2.1
    have entry : t.scalar 0 (k + a.cols * i.val) = a.data i j :=
      Dense.cell (f.keep (by decide) mat) i j
    have x : t.scalar 1 k = a.x j := f.keep (by decide) hs.2.2.2.1 j
    unfold v
    rw [sum, f.nat, hs.2.1, entry, x]
    exact congrArg (_ + ·) (pad_val w j).symm

theorem denseImplementation : Implements denseProgram (inputs dense) (vectorLayout 3)
    (GraphOf (product dense)) denseCost (scalarBank 3) := by
  intro a s hs
  have loop : Hoare denseProgram (· = s) (rowsDone a s a.rows) (denseCost a) := by
    apply Hoare.loop_const _ a.rows (rowsDone a s) (3 + (3 + a.cols * 17))
    · rintro _ rfl
      exact ⟨hs.1, ScalarFrame.refl _ _, fun _ h => by omega⟩
    exact fun i hi => row_spec a s hs ⟨i,hi⟩
  obtain ⟨⟨f,v⟩,tm⟩ := loop s rfl
  exact ⟨⟨f.frame, _, rfl, (congrFun (congrFun f.nat 0) 0).trans hs.1,
    fun i => v i i.isLt⟩, tm⟩

def denseMV : MatVec dense denseCost := ⟨denseProgram, denseImplementation⟩
def denseAlgorithm := algorithm dense denseMV

theorem dense_linear (L : Filter (Input Dense.Mat)) :
    ComputableInO (inputs dense) (scalarLayout 4) (GraphOf (target dense)) L
      (fun a => a.rows * a.cols + a.rows + 1) := by
  apply denseAlgorithm.computable.bigO L _ 20
  intro a
  unfold denseCost Dot.budget
  simp only [Nat.mul_add, ← Nat.mul_assoc]
  rw [Nat.mul_assoc 20 a.rows a.cols]
  omega

end
end RealRAM.Bilinear
