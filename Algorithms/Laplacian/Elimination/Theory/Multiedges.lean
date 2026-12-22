import Algorithms.Laplacian.Schur.Theory.Clique
import Algorithms.Laplacian.Schur.Theory.Error

/-! Sparse elimination works with individual copies. Loops have zero
Laplacian and are never presented to the sampler. -/
namespace GraphAlgorithms.Elim
open MatrixAlgorithms (Vec)
noncomputable section
open Matrix Finset GraphAlgorithms.Schur MatrixAlgorithms.SparseFactor
variable {n m : ℕ}

structure Edge (n : ℕ) where
  a : Fin n
  b : Fin n
  w : ℝ
  pos : 0 < w

abbrev Bag (n : ℕ) := List (Edge n)

def graph (L : Bag n) : Graph n L.length :=
  ⟨fun i => (L.get i).a,fun i => (L.get i).b,fun i => (L.get i).w,fun i => (L.get i).pos.le⟩

def inc (a b i : Fin n) : ℝ := (if i = a then 1 else 0) - (if i = b then 1 else 0)
def term (i j : Fin n) (e : Edge n) := inc e.a e.b i * (e.w * inc e.a e.b j)
def cost (x : Vec n) (e : Edge n) := e.w * (x e.a - x e.b)^2

theorem entry (L : Bag n) (i j : Fin n) :
    (graph L).lap i j = (L.map (term i j)).sum := by
  rw [Graph.lap,Matrix.mul_apply,← Fin.sum_univ_fun_getElem]
  apply sum_congr rfl
  intro e _
  rw [diagonal_mul]
  rfl

theorem energy (L : Bag n) (x : Vec n) :
    (graph L).energy x = (L.map (cost x)).sum := by
  rw [Graph.energy_eq,← Fin.sum_univ_fun_getElem]
  rfl

/-- Normalize the input and split each positive conductance into r copies. -/
def copies (G : Graph n m) (r : ℕ) (hr : 0 < r) (e : Fin m) : Bag n :=
  if h : 0 < G.weight e then
    List.replicate r ⟨G.src e,G.dst e,G.weight e / r,by positivity⟩
  else []

def split (G : Graph n m) (r : ℕ) (hr : 0 < r) :=
  (List.finRange m).flatMap (copies G r hr)

theorem split_size (G : Graph n m) (r : ℕ) (hr : 0 < r) :
    (split G r hr).length ≤ m * r := by
  have bound (l : List (Fin m)) : (l.flatMap (copies G r hr)).length ≤ l.length * r := by
    induction l with
    | nil => simp
    | cons e l ih =>
      have le : (copies G r hr e).length ≤ r := by unfold copies; split <;> simp
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      omega
  simpa [split] using bound (List.finRange m)

theorem split_lap (G : Graph n m) (r : ℕ) (hr : 0 < r) :
    (graph (split G r hr)).lap = G.lap := by
  ext i j
  rw [entry,Graph.lap,Matrix.mul_apply,Fin.sum_univ_def]
  unfold split
  generalize List.finRange m = l
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
    congr 1
    rw [diagonal_mul,Matrix.transpose_apply]
    unfold copies
    split
    · rw [List.map_replicate,List.sum_replicate,nsmul_eq_mul]
      simp only [term,inc,Graph.incidence,of_apply]
      field_simp
    · have z := le_antisymm (not_lt.mp ‹¬ 0 < G.weight e›) (G.nonneg e)
      simp [z]

def touches (k : Fin n) (e : Edge n) : Bool :=
  decide (e.a ≠ e.b ∧ (k = e.a ∨ k = e.b))

def other (k : Fin n) (e : Edge n) := if k = e.a then e.b else e.a
def star (L : Bag n) (k : Fin n) := L.filter (touches k)
def rest (L : Bag n) (k : Fin n) := L.filter (fun e => !touches k e)
def degree (L : Bag n) (k : Fin n) := (star L k).length
def endpoint (L : Bag n) (k : Fin n) (i : Fin (degree L k)) :=
  other k ((star L k).get i)
def weights (L : Bag n) (k : Fin n) (i : Fin (degree L k)) :=
  ((star L k).get i).w

theorem weights_pos (L : Bag n) (k : Fin n) (i : Fin (degree L k)) :
    0 < weights L k i := ((star L k).get i).pos

theorem partition (L : Bag n) (k : Fin n) : (star L k ++ rest L k).Perm L :=
  List.filter_append_perm _ _

theorem handshake (L : Bag n) (V : Finset (Fin n)) :
    ∑ k ∈ V, degree L k ≤ 2 * L.length := by
  induction L with
  | nil => simp [degree,star]
  | cons e l ih =>
    have le (k : Fin n) : degree (e :: l) k ≤
        degree l k + (if k = e.a then 1 else 0) + (if k = e.b then 1 else 0) := by
      simp only [degree,star,List.filter_cons,touches,decide_eq_true_eq]
      split_ifs <;> grind
    refine (sum_le_sum (fun i _ => le i)).trans ?_
    simp only [sum_add_distrib,sum_ite_eq',List.length_cons]
    split_ifs <;> omega

def Quiet (L : Bag n) (k : Fin n) := ∀ e ∈ L, touches k e = false

theorem quiet_row {L : Bag n} {k : Fin n} (q : Quiet L k) (i : Fin n) :
    (graph L).lap k i = 0 := by
  rw [entry]
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
  have h := q e he
  by_cases same : e.a = e.b
  · simp [term,inc,same]
  simp [touches,same] at h
  simp [term,inc,h]

theorem rest_quiet (L : Bag n) (k : Fin n) : Quiet (rest L k) k := by
  intro e he
  simpa using (List.mem_filter.mp he).2

theorem star_term {e : Edge n} {k : Fin n} (h : touches k e = true) (i : Fin n) (ne : k ≠ i) :
    term k i e = -(if other k e = i then e.w else 0) := by
  simp only [touches,decide_eq_true_eq] at h
  rcases h with ⟨h,rfl|rfl⟩
  · simp [term,inc,h,other,Ne.symm ne]
    split_ifs <;> grind
  · simp [term,inc,Ne.symm h,other,Ne.symm ne]
    split_ifs <;> grind

theorem listed (L : Bag n) (d : Vec n) (k i : Fin n) :
    weight (system (graph L) d) k i =
      ∑ j, if endpoint L k j = i then weights L k j else 0 := by
  have touch (j : Fin (degree L k)) : touches k ((star L k).get j) = true :=
    (List.mem_filter.mp (List.get_mem _ j)).2
  by_cases ne : k = i
  · subst i
    rw [weight,ite_eq_left rfl]
    symm
    apply sum_eq_zero
    intro j _
    have h := touch j
    simp only [touches,decide_eq_true_eq] at h
    unfold endpoint other
    split_ifs <;> grind
  have perm := ((partition L k).map (term k i)).sum_eq
  rw [List.map_append,List.sum_append,← entry (rest L k),quiet_row (rest_quiet L k),add_zero] at perm
  rw [weight,ite_eq_right ne,system,Matrix.add_apply,diagonal_apply,ite_eq_right ne,zero_add,entry,
      ← perm,← Fin.sum_univ_fun_getElem,← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by
    exact (neg_eq_iff_eq_neg.mpr (star_term (touch j) i ne))

theorem star_energy (L : Bag n) (k : Fin n) (x : Vec n) :
    ((star L k).map (cost x)).sum =
      GraphAlgorithms.CliqueSample.star (weights L k) (x ∘ endpoint L k) (x k) := by
  rw [← Fin.sum_univ_fun_getElem,GraphAlgorithms.CliqueSample.star]
  apply sum_congr rfl
  intro i _
  have h := (List.mem_filter.mp ((star L k).get_mem i)).2
  simp only [touches,decide_eq_true_eq] at h
  change cost x ((star L k).get i) =
    ((star L k).get i).w * (x k - x (other k ((star L k).get i)))^2
  generalize (star L k).get i = e at *
  rcases h with ⟨h,rfl|rfl⟩
  · simp [other,cost]
  · rw [other,ite_eq_right (Ne.symm h),cost]; ring

end
end GraphAlgorithms.Elim
