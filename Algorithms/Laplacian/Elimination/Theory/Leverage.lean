import Algorithms.Laplacian.Sampling.Clique.Theory.Batch

/-! An energy formulation of the effective-resistance triangle inequality.
Clip the test vector at the pivot's potential. The two clipped energies
share one budget, so the bound per copy never deteriorates with depth. -/
namespace GraphAlgorithms.Elim
open MatrixAlgorithms (Vec)
noncomputable section
open Finset
variable {n m r : ℕ} {G : Graph n m} {L : Bag n} {k : Fin n}

/-- A copy has leverage at most 1/r in the original input graph. -/
def Light (G : Graph n m) (r : ℕ) (e : Edge n) :=
  ∀ x, (r:ℝ) * cost x e ≤ G.energy x

def Bounded (G : Graph n m) (r : ℕ) (L : Bag n) := ∀ e ∈ L, Light G r e

theorem split_bounded (G : Graph n m) (r : ℕ) (hr : 0 < r) :
    Bounded G r (split G r hr) := by
  intro e he x
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp he
  unfold copies at hi
  split at hi
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hi
    rw [Graph.energy_eq]
    refine le_trans (le_of_eq ?_) (single_le_sum (fun j _ =>
      mul_nonneg (G.nonneg j) (sq_nonneg _)) (mem_univ i))
    simp only [cost]
    field_simp
  simp at hi

private theorem clip_sq (a b c : ℝ) :
    (min a c - min b c)^2 + (max a c - max b c)^2 ≤ (a-b)^2 := by
  simp only [min_def,max_def]
  split_ifs <;> nlinarith

theorem clip_energy (G : Graph n m) (x : Vec n) (c : ℝ) :
    G.energy (fun i => min (x i) c) + G.energy (fun i => max (x i) c) ≤ G.energy x := by
  simp only [Graph.energy_eq,← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (clip_sq _ _ _) (G.nonneg i)

private theorem series (a b u v c : ℝ) (ha : 0 < a) (hb : 0 < b) (le : u ≤ v) :
    a*b/(a+b) * (u-v)^2 ≤ a * (min u c - c)^2 + b * (max v c - c)^2 := by
  let l := c - min u c
  let h := max v c - c
  have gap : v-u ≤ l+h := by
    unfold l h
    linarith only [min_le_left u c,le_max_left v c]
  have sq := pow_le_pow_left₀ (sub_nonneg.mpr le) gap 2
  rw [sub_sq_comm u v,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left sq (mul_pos ha hb).le).trans ?_
  rw [sub_sq_comm (min u c) c]
  change a*b * (l+h)^2 ≤ (a*l^2 + b*h^2) * (a+b)
  nlinarith only [sq_nonneg (a*l-b*h)]

theorem cost_at {e : Edge n} (h : touches k e = true) (x : Vec n) :
    cost x e = e.w * (x (other k e) - x k)^2 := by
  simp only [touches,decide_eq_true_eq] at h
  rcases h.2 with rfl|rfl
  · simp [cost,other,sub_sq_comm]
  simp [cost,other,Ne.symm h.1]

private theorem ordered {a b : Edge n} (la : Light G r a) (lb : Light G r b)
    (ha : touches k a = true) (hb : touches k b = true) (x : Vec n)
    (le : x (other k a) ≤ x (other k b)) :
    (r:ℝ) * cost x (join a b k) ≤ G.energy x := by
  have u := la (fun i => min (x i) (x k))
  have v := lb (fun i => max (x i) (x k))
  rw [cost_at ha,min_self] at u
  rw [cost_at hb,max_self] at v
  refine le_trans ?_ ((add_le_add u v).trans (clip_energy G x (x k)))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (series _ _ _ _ _ a.pos b.pos le) (Nat.cast_nonneg _)

theorem Light.join {a b : Edge n} (la : Light G r a) (lb : Light G r b)
    (ha : touches k a = true) (hb : touches k b = true) : Light G r (Elim.join a b k) := by
  intro x
  rcases le_total (x (other k a)) (x (other k b)) with le|le
  · exact ordered la lb ha hb x le
  have eq : cost x (Elim.join a b k) = cost x (Elim.join b a k) := by
    simp only [cost,Elim.join]
    rw [mul_comm a.w,add_comm a.w,sub_sq_comm]
  rw [eq]
  exact ordered lb la hb ha x le

theorem Bounded.draw (h : Bounded G r L) (k : Fin n) (p : Pair (degree L k)) :
    Light G r (Elim.draw L k p) := by
  obtain ⟨a,ha⟩ := List.mem_filter.mp ((star L k).get_mem p.1)
  obtain ⟨b,hb⟩ := List.mem_filter.mp ((star L k).get_mem p.2)
  exact (h _ a).join (h _ b) ha hb

theorem Bounded.update (h : Bounded G r L) (k : Fin n) (t : Tape (degree L k)) :
    Bounded G r (Elim.update L k t) := by
  intro e he
  rcases List.mem_append.mp he with old|newEdge
  · exact h e (List.mem_filter.mp old).1
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp newEdge
  exact h.draw _ _

end
end GraphAlgorithms.Elim
