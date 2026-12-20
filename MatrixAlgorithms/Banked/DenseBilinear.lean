import MatrixAlgorithms.Banked.Bilinear

namespace RealRAM.Bilinear
open Matrix Finset
noncomputable section

/-- Address j + c*i uses the inner and outer counter. No integer division. -/
def accumulateAt (w x o : ℕ) : Cmd 2 :=
  .store o (.index 1) (.add (.load o (.index 1))
    (.mul (.load w (.add (.index 0) (.mul (.load 0 (.lit 1)) (.index 1))))
      (.load x (.index 0))))

def rowAt (w x o : ℕ) : Cmd 1 :=
  .store o (.index 0) .zero ;; .forRange (.load 0 (.lit 1)) (accumulateAt w x o)

def denseAt (w x o : ℕ) : Program := .forRange (.load 0 (.lit 0)) (rowAt w x o)

def accumulate := accumulateAt 0 1 3
def row := rowAt 0 1 3
def denseProgram := denseAt 0 1 3

def denseCost (a : Input Dense.Mat) := 3 + a.rows * (3 + (3 + a.cols * 17) + 2)

private def rowsDone (o : ℕ) (a : Input Dense.Mat) (s : Memory) (k : ℕ) (t : Memory) :=
  ScalarFrame o s t ∧ ∀ j : Fin a.rows, j.val < k → t.scalar o j = (a.data *ᵥ a.x) j

private theorem row_spec {wgt src o : ℕ} (hw : wgt ≠ o) (hx : src ≠ o) (a : Input Dense.Mat) (s : Memory) (hc : s.nat 0 1 = a.cols)
    (mat : Holds wgt (Dense.flat a.data) s) (vec : Holds src a.x s)
    (i : Fin a.rows) :
    Hoare (rowAt wgt src o) (rowsDone o a s i) (rowsDone o a s (i.val+1))
      (3 + (3 + a.cols * 17)) (push i emptyEnv) := by
  let w : Vec a.cols := fun j => a.data i j * a.x j
  let I : ℕ → Assertion := fun k t =>
    rowsDone o a s i t ∧ t.scalar o i = ∑ j ∈ range k, pad w j
  have init : Hoare (ext := false) (.store o (.index 0) .zero)
      (rowsDone o a s i) (I 0) 3 (push i emptyEnv) := by
    rintro t ⟨f,h⟩
    refine ⟨?_, le_rfl⟩
    change I 0 (t.write o i 0)
    refine ⟨⟨f.write _ _,fun j hj => ?_⟩, by simp⟩
    rw [read_write, ite_eq_right (ne_of_lt hj), h j hj]
  apply init.seq
  apply (Hoare.loop_const (p := accumulateAt wgt src o) (e := push i emptyEnv) (P := I 0)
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
    exact ⟨(congrFun (congrFun ht.1.1.nat 0) 1).trans hc, ht⟩
  · rintro k hk t ⟨⟨f,h⟩,sum⟩
    let j : Fin a.cols := ⟨k,hk⟩
    let v := t.scalar o i + t.scalar wgt (k + t.nat 0 1 * i.val) * t.scalar src k
    refine ⟨?_, le_rfl⟩
    change I (k+1) (t.write o i v)
    refine ⟨⟨f.write _ _,fun l hl => ?_⟩, ?_⟩
    · rw [read_write, ite_eq_right (ne_of_lt hl), h l hl]
    rw [read_write, ite_eq_left rfl, sum_range_succ]
    have entry : t.scalar wgt (k + a.cols * i.val) = a.data i j :=
      Dense.cell (f.keep hw mat) i j
    have x : t.scalar src k = a.x j := f.keep hx vec j
    unfold v
    rw [sum, f.nat, hc, entry, x]
    exact congrArg (_ + ·) (pad_val w j).symm

theorem denseAt_spec {wgt src o : ℕ} (hw : wgt ≠ o) (hx : src ≠ o)
    (a : Input Dense.Mat) (s : Memory) (hr : s.nat 0 0 = a.rows) (hc : s.nat 0 1 = a.cols)
    (mat : Holds wgt (Dense.flat a.data) s) (vec : Holds src a.x s) :
    Hoare (denseAt wgt src o) (· = s)
      (fun t => ScalarFrame o s t ∧ Holds o (a.data *ᵥ a.x) t) (denseCost a) := by
  apply (Hoare.loop_const (p := rowAt wgt src o) (P := (· = s)) (e := emptyEnv)
    (.load 0 (.lit 0)) a.rows (rowsDone o a s) (3 + (3 + a.cols * 17)) ?_
    (fun i hi => row_spec hw hx a s hc mat vec ⟨i,hi⟩)).post
  · exact fun _ h => ⟨h.1, fun i => h.2 i i.isLt⟩
  · rintro _ rfl
    exact ⟨hr, ScalarFrame.refl _ _, fun _ h => by omega⟩

theorem denseImplementation : Implements denseProgram (inputs dense) (vectorLayout 3)
    (GraphOf (product dense)) denseCost (scalarBank 3) := by
  rintro a s ⟨hr,hc,mat,x,_⟩
  obtain ⟨⟨f,v⟩,tm⟩ := denseAt_spec (wgt := 0) (src := 1) (o := 3)
    (by decide) (by decide) a s hr hc mat x s rfl
  exact ⟨⟨f.frame, _, rfl, (congrFun (congrFun f.nat 0) 0).trans hr, v⟩, tm⟩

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
