import Algorithms.Laplacian.Elimination.Theory.Multiedges

/-! One batch of independent edge pairs. A star of size zero has a single
empty tape with mass one, so isolates need no special random choice. -/
namespace GraphAlgorithms.Elim
open MatrixAlgorithms (Vec)
noncomputable section
open Matrix Finset GraphAlgorithms.Schur MatrixAlgorithms.SparseFactor
variable {n r : ℕ}

abbrev Pair (r : ℕ) := Fin r × Fin r
abbrev Tape (r : ℕ) := Fin r → Pair r

def prob (w : Vec r) (t : Tape r) :=
  ∏ i, GraphAlgorithms.CliqueSample.mass w (t i).1 (t i).2

theorem prob_nonneg (w : Vec r) (hw : ∀ i, 0 < w i) (t : Tape r) : 0 ≤ prob w t :=
  prod_nonneg fun i _ => (GraphAlgorithms.CliqueSample.distribution w (Nat.zero_lt_of_lt i.isLt) hw).1 _ _

theorem prob_sum (w : Vec r) (hw : ∀ i, 0 < w i) : ∑ t, prob w t = 1 := by
  unfold prob
  rw [← Fintype.prod_sum (fun (_ : Fin r) (p : Pair r) => GraphAlgorithms.CliqueSample.mass w p.1 p.2)]
  apply prod_eq_one
  intro i _
  rw [Fintype.sum_prod_type]
  exact (GraphAlgorithms.CliqueSample.distribution w (Nat.zero_lt_of_lt i.isLt) hw).2

theorem one_draw (w : Vec r) (hw : ∀ i, 0 < w i) (f : Pair r → ℝ) (i : Fin r) :
    (∑ t, prob w t * f (t i)) = ∑ a, ∑ b, GraphAlgorithms.CliqueSample.mass w a b * f (a,b) := by
  let g (j : Fin r) (p : Pair r) :=
    GraphAlgorithms.CliqueSample.mass w p.1 p.2 * (if i = j then f p else 1)
  have eq (t : Tape r) : prob w t * f (t i) = ∏ j, g j (t j) := by
    simp only [g,prod_mul_distrib,prob,prod_ite_eq,mem_univ,ite_true]
  simp_rw [eq]
  rw [← Fintype.prod_sum g,prod_eq_single i]
  · simp [g,Fintype.sum_prod_type]
  · intro j _ ne
    simp only [g,ite_eq_right (Ne.symm ne),mul_one,Fintype.sum_prod_type]
    exact (GraphAlgorithms.CliqueSample.distribution w (Nat.zero_lt_of_lt i.isLt) hw).2
  · simp

def join (a b : Edge n) (k : Fin n) : Edge n :=
  ⟨other k a,other k b,a.w*b.w/(a.w+b.w),
    div_pos (mul_pos a.pos b.pos) (add_pos a.pos b.pos)⟩

variable (L : Bag n) (k : Fin n)

def draw (p : Pair (degree L k)) :=
  join ((star L k).get p.1) ((star L k).get p.2) k

def batch (t : Tape (degree L k)) := List.ofFn (fun i => draw L k (t i))
def update (t : Tape (degree L k)) := rest L k ++ batch L k t

theorem size (t : Tape (degree L k)) : (update L k t).length = L.length := by
  rw [update,List.length_append,batch,List.length_ofFn,add_comm]
  exact (List.length_append ..).symm.trans (partition L k).length_eq

theorem endpoint_ok (i : Fin (degree L k)) :
    endpoint L k i ≠ k ∧ ∀ j, Quiet L j → endpoint L k i ≠ j := by
  obtain ⟨mem,h⟩ := List.mem_filter.mp ((star L k).get_mem i)
  simp only [touches,decide_eq_true_eq] at h
  unfold endpoint
  generalize (star L k).get i = e at *
  have a (j) (q : Quiet L j) := q e mem
  simp only [touches,decide_eq_false_iff_not] at a
  unfold other
  split <;> grind

theorem update_quiet (t : Tape (degree L k)) (j : Fin n) (h : j = k ∨ Quiet L j) :
    Quiet (update L k t) j := by
  intro e he
  rcases List.mem_append.mp he with f|f
  · rcases h with rfl|q
    · exact rest_quiet _ _ e f
    exact q e (List.mem_filter.mp f).1
  change e ∈ List.ofFn _ at f
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp f
  have ne (a : Fin (degree L k)) : j ≠ endpoint L k a := by
    rcases h with rfl|q
    · exact Ne.symm (endpoint_ok _ _ _).1
    exact Ne.symm ((endpoint_ok L k a).2 j q)
  simpa only [touches,decide_eq_false_iff_not] using
    (show ¬ ((draw L k (t i)).a ≠ (draw L k (t i)).b ∧
      (j = (draw L k (t i)).a ∨ j = (draw L k (t i)).b)) from
      fun h => h.2.elim (ne (t i).1) (ne (t i).2))

theorem batch_mean (x : Vec n) :
    (∑ t, prob (weights L k) t * (graph (batch L k t)).energy x) =
    GraphAlgorithms.CliqueSample.clique (weights L k) (x ∘ endpoint L k) := by
  by_cases h : 0 < degree L k
  · let f := fun p => cost x (draw L k p)
    have eq (t) : (graph (batch L k t)).energy x = ∑ i, f (t i) := by
      rw [energy,batch,List.map_ofFn,List.sum_ofFn]
      rfl
    simp_rw [eq,mul_sum]
    rw [sum_comm]
    simp_rw [one_draw _ (weights_pos L k) f]
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact GraphAlgorithms.CliqueSample.unbiased (weights L k) (x ∘ endpoint L k) h (weights_pos L k)
  have : IsEmpty (Fin (degree L k)) := ⟨fun i => h (Nat.zero_lt_of_lt i.isLt)⟩
  simp [batch,energy,List.map_ofFn,List.sum_ofFn,GraphAlgorithms.CliqueSample.clique]

/-- The law of the *whole* output multigraph agrees in expectation with
the exact Schur complement, including repeated endpoints and isolates. -/
theorem update_mean (x : Vec n) :
    (∑ t, prob (weights L k) t * (graph (update L k t)).energy x) =
    quad (schur (graph L).lap k) x := by
  have sums (t) : (graph (update L k t)).energy x =
      (graph (rest L k)).energy x + (graph (batch L k t)).energy x := by
    simp [energy,update]
  simp_rw [sums,mul_add]
  rw [sum_add_distrib,← sum_mul,prob_sum _ (weights_pos L k),one_mul,batch_mean]
  by_cases h : 0 < degree L k
  · have list : ∀ i, weight (graph L).lap k i =
        ∑ j, if endpoint L k j = i then weights L k j else 0 := by
      simpa [system] using listed L (fun _ => 0) k
    rw [replace_star (lap_network _) (lap_shift _ _) _ _ h (weights_pos L k) list,
      ← star_energy]
    have eq := ((partition L k).map (cost x)).sum_eq
    rw [List.map_append,List.sum_append] at eq
    change _ = (graph L).energy x - _ + _
    rw [energy,energy,← eq]
    ring
  have emp : star L k = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos h)
  have q : Quiet L k := by
    intro e he
    by_contra ne
    have : e ∈ star L k := List.mem_filter.mpr ⟨he,by simpa using ne⟩
    simp [emp] at this
  have eq := ((partition L k).map (cost x)).sum_eq
  rw [emp,List.nil_append] at eq
  have same : schur (graph L).lap k = (graph L).lap := by
    ext i j
    simp [schur,quiet_row q]
  have : IsEmpty (Fin (degree L k)) := ⟨fun i => h (Nat.zero_lt_of_lt i.isLt)⟩
  rw [same,energy,eq,← energy]
  simp [GraphAlgorithms.CliqueSample.clique,Graph.energy,quad]

end
end GraphAlgorithms.Elim
