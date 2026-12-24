import Algorithms.Solvers.SDP.Theory.Pattern
import Applications.Cut.Nonuniform.Relaxation.Theory.Matrix
import Applications.Cut.Nonuniform.Relaxation.Theory.Normalize

/-! Bounded Gram formulation of the nonuniform cut SDP. Only triangles
on distinct vertices need a scalar block. The demand lower bound
preserves an interior, and exact demand normalization follows the solve. -/
namespace SC.Solver
open MatrixAlgorithms.SDP MatrixAlgorithms.Ellipsoid Form Pattern Matrix

variable {n : ℕ} (D : Fin n → Fin n → ℚ) (B : ℚ)

def gram (n : ℕ) (B : ℚ) : Pattern n := ⟨fun _ _ => true,fun _ _ => rfl,0,B⟩

def distance (i j : Fin n) : Form (n*n) :=
  let P := gram n B
  P.entry i i + P.entry j j - (2:ℚ) • P.entry i j

def score (W : Fin n → Fin n → ℚ) (B : ℚ) : Form (n*n) :=
  ∑ i, ∑ j, W i j • distance B i j

def triangle (i j k : Fin n) : System (n*n) :=
  if i ≠ j ∧ j ≠ k ∧ i ≠ k then [ge (distance B i j + distance B j k - distance B i k)]
  else []

def triangles (n : ℕ) (B : ℚ) : System (n*n) :=
  (List.ofFn fun i : Fin n => (List.ofFn fun j : Fin n =>
    (List.ofFn fun k : Fin n => triangle B i j k).flatten).flatten).flatten

def system := ge (score D B - Form.const 1) :: ((gram n B).core ++ triangles n B)

variable (x : Pattern.Array n ℝ)

theorem distance_val (i j : Fin n) :
    val (distance B i j) x = gramMetric ((gram n B).read x) i j := by
  simp [distance,val_entry,gramMetric]

theorem score_val :
    val (score D B) x = cost (realWeights D) (gramMetric ((gram n B).read x)) := by
  simp [score,cost,distance_val,realWeights]

theorem triangle_margin (i j k : Fin n) (r : ℝ) :
    System.Margin (triangle B i j k) r x ↔
    (i ≠ j → j ≠ k → i ≠ k →
      gramMetric ((gram n B).read x) i k + r ≤
        gramMetric ((gram n B).read x) i j + gramMetric ((gram n B).read x) j k) := by
  unfold triangle
  split
  · next h => simp [System.Margin,distance_val,h.1,h.2.1,h.2.2,le_sub_iff_add_le',ge_margin]
  · next h => simp [System.Margin]; exact fun a b c => (h ⟨a,b,c⟩).elim

theorem system_margin (r : ℝ) :
    System.Margin (system D B) r x ↔
    1 + r ≤ cost (realWeights D) (gramMetric ((gram n B).read x)) ∧
    System.Margin (gram n B).core r x ∧
    ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
      gramMetric ((gram n B).read x) i k + r ≤
        gramMetric ((gram n B).read x) i j + gramMetric ((gram n B).read x) j k := by
  have flat {α : Type} (l : List (List α)) (p : α → Prop) :
      (∀ a ∈ l.flatten, p a) ↔ (∀ s ∈ l, ∀ a ∈ s, p a) := by
    simp only [List.mem_flatten,forall_exists_index,and_imp]
    exact ⟨fun h s hs a ha => h a s hs ha,fun h a s hs ha => h s hs a ha⟩
  simp only [system,System.Margin,List.mem_cons,List.mem_append,or_imp,forall_and,
    forall_eq,ge_margin,val_sub,score_val,val_const,Rat.cast_one,le_sub_iff_add_le',
    triangles,flat,List.forall_mem_ofFn_iff]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun i => forall_congr' fun j => forall_congr' fun k => triangle_margin B x i j k r

theorem metric_nonneg {M : Block n ℝ} (h : M.PosSemidef) (i j : Fin n) :
    0 ≤ gramMetric M i j := by
  obtain ⟨sym,pos⟩ := (posSemidef_iff M).mp h
  obtain ⟨_,_,_,eq⟩ := real_distances M sym pos
  rw [gramMetric,←eq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem feasible :
    System.Feasible (system D B) x ↔
    1 ≤ cost (realWeights D) (gramMetric ((gram n B).read x)) ∧
    System.Feasible (gram n B).core x ∧
    ∀ i j k : Fin n,
      gramMetric ((gram n B).read x) i k ≤
        gramMetric ((gram n B).read x) i j + gramMetric ((gram n B).read x) j k := by
  have margin (L : System (n*n)) : System.Feasible L x ↔ System.Margin L 0 x := by
    simp [System.Feasible,System.Margin,Pencil.margin_zero]
  rw [margin,system_margin,←margin]
  simp only [add_zero]
  refine and_congr_right fun _ => and_congr_right fun hx => ⟨?_,fun h i j k _ _ _ => h i j k⟩
  intro h i j k
  let M := (gram n B).read x
  have self (a : Fin n) : gramMetric M a a = 0 := by unfold gramMetric; ring
  by_cases a : i = j
  · subst j
    rw [self,zero_add]
  by_cases b : j = k
  · subst k
    rw [self,add_zero]
  by_cases c : i = k
  · subst k
    rw [self]
    have pos := ((gram n B).feasible x).mp hx |>.1
    exact add_nonneg (metric_nonneg pos i j) (metric_nonneg pos j i)
  exact h i j k a b c

theorem recover {M : Block n ℝ} (h : M.PosSemidef) : (gram n B).read (flatten M) = M :=
  read_flatten _ h fun _ _ bad => by simp [gram] at bad

theorem lift {M : Fin n → Fin n → ℝ} (h : (Matrix.of M).PosSemidef)
    (hb : ∀ i j, |M i j| ≤ B)
    (ht : ∀ i j k, gramMetric M i k ≤ gramMetric M i j + gramMetric M j k)
    (hd : 1 ≤ cost (realWeights D) (gramMetric M)) :
    System.Feasible (system D B) (flatten (Matrix.of M)) := by
  rw [feasible,Pattern.feasible,recover B h]
  exact ⟨hd,⟨h,fun _ => hb _ _⟩,ht⟩

theorem outer : OuterBound (System.Feasible (system D B)) ((cap n:ℝ)*B) :=
  fun x hx => (gram n B).outer x ((feasible D B x).mp hx).2.1

end SC.Solver
