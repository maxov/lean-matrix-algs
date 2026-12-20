import MatrixAlgorithms.Banked.Dense
import RealRAM.Layouts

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

variable {m n : ℕ}

private def rowsDone (o : ℕ) (A : Dense.Mat m n) (v₀ : Vec n) (s : Memory) (k : ℕ) (t : Memory) :=
  ScalarFrame o s t ∧ ∀ j : Fin m, j.val < k → t.scalar o j = (A *ᵥ v₀) j

private theorem row_spec {wgt src o : ℕ} (hw : wgt ≠ o) (hx : src ≠ o) (A : Dense.Mat m n) (v₀ : Vec n) (s : Memory) (hc : s.nat 0 1 = n)
    (mat : Holds wgt (Dense.flat A) s) (vec : Holds src v₀ s)
    (i : Fin m) :
    Hoare (rowAt wgt src o) (rowsDone o A v₀ s i) (rowsDone o A v₀ s (i.val+1))
      (3 + (3 + n * 17)) (push i emptyEnv) := by
  let w : Vec n := fun j => A i j * v₀ j
  let I : ℕ → Assertion := fun k t =>
    rowsDone o A v₀ s i t ∧ t.scalar o i = ∑ j ∈ range k, pad w j
  have init : Hoare (ext := false) (.store o (.index 0) .zero)
      (rowsDone o A v₀ s i) (I 0) 3 (push i emptyEnv) := by
    rintro t ⟨f,h⟩
    refine ⟨?_, le_rfl⟩
    change I 0 (t.write o i 0)
    refine ⟨⟨f.write _ _,fun j hj => ?_⟩, by simp⟩
    rw [read_write, ite_eq_right (ne_of_lt hj), h j hj]
  apply init.seq
  apply (Hoare.loop_const (p := accumulateAt wgt src o) (e := push i emptyEnv) (P := I 0)
    (.load 0 (.lit 1)) n I 15 ?_ ?_).post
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
    let j : Fin n := ⟨k,hk⟩
    let v := t.scalar o i + t.scalar wgt (k + t.nat 0 1 * i.val) * t.scalar src k
    refine ⟨?_, le_rfl⟩
    change I (k+1) (t.write o i v)
    refine ⟨⟨f.write _ _,fun l hl => ?_⟩, ?_⟩
    · rw [read_write, ite_eq_right (ne_of_lt hl), h l hl]
    rw [read_write, ite_eq_left rfl, sum_range_succ]
    have entry : t.scalar wgt (k + n * i.val) = A i j :=
      Dense.cell (f.keep hw mat) i j
    have x : t.scalar src k = v₀ j := f.keep hx vec j
    unfold v
    rw [sum, f.nat, hc, entry, x]
    exact congrArg (_ + ·) (pad_val w j).symm

theorem denseAt_spec {wgt src o : ℕ} (hw : wgt ≠ o) (hx : src ≠ o)
    (A : Dense.Mat m n) (v₀ : Vec n) (s : Memory) (hr : s.nat 0 0 = m) (hc : s.nat 0 1 = n)
    (mat : Holds wgt (Dense.flat A) s) (vec : Holds src v₀ s) :
    Hoare (denseAt wgt src o) (· = s)
      (fun t => ScalarFrame o s t ∧ Holds o (A *ᵥ v₀) t) (3 + m * (3 + (3 + n * 17) + 2)) := by
  apply (Hoare.loop_const (p := rowAt wgt src o) (P := (· = s)) (e := emptyEnv)
    (.load 0 (.lit 0)) m (rowsDone o A v₀ s) (3 + (3 + n * 17)) ?_
    (fun i hi => row_spec hw hx A v₀ s hc mat vec ⟨i,hi⟩)).post
  · exact fun _ h => ⟨h.1, fun i => h.2 i i.isLt⟩
  · rintro _ rfl
    exact ⟨hr, ScalarFrame.refl _ _, fun _ h => by omega⟩

end
end RealRAM.Bilinear
