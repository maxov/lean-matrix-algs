import Algorithms.Laplacian.Schur.Theory.Triangular
import Algorithms.Laplacian.Solve.Theory.Connected

/-! Symmetric sparse storage. Each strictly upper nonzero is stored
once with its sign reversed. The diagonal is determined by row sums. -/
namespace GraphAlgorithms.Schur.Sparse
open Matrix Finset
noncomputable section
variable {n m q : ℕ} {A : Mat n}

def upper (A : Mat n) :=
  (univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ A p.1 p.2 < 0

def graph (A : Mat n) (e : Fin q ≃ ↥(upper A)) : Graph n q :=
  ⟨fun i => (e i).val.1,fun i => (e i).val.2,
    fun i => -A (e i).val.1 (e i).val.2,
    fun i => neg_nonneg.mpr (mem_filter.mp (e i).property).2.2.le⟩

theorem records (e : Fin q ≃ ↥(upper A)) : q ≤ nnz A := by
  have size : q = (upper A).card := by simpa using Fintype.card_congr e
  rw [size]
  apply card_le_card
  intro p hp
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2.2.ne⟩

theorem ordered (e : Fin q ≃ ↥(upper A)) (a : Fin q) : (graph A e).src a < (graph A e).dst a :=
  (mem_filter.mp (e a).property).2.1

theorem positive (e : Fin q ≃ ↥(upper A)) (a : Fin q) : 0 < (graph A e).weight a :=
  neg_pos.mpr (mem_filter.mp (e a).property).2.2

private theorem off (h : Network A) (e : Fin q ≃ ↥(upper A)) {i j : Fin n} (lt : i < j) :
    (graph A e).lap i j = A i j := by
  let G := graph A e
  have term (a : Fin q) :
      (if i = G.src a then G.weight a else 0) * (if j = G.dst a then 1 else 0) +
      (if i = G.dst a then G.weight a else 0) * (if j = G.src a then 1 else 0) =
      if (e a).val = (i,j) then -A i j else 0 := by
    have le : G.src a < G.dst a := ordered e a
    have val : (e a).val = (G.src a,G.dst a) := rfl
    rw [val]
    simp only [Prod.mk.injEq]
    have wt : G.weight a = -A (G.src a) (G.dst a) := rfl
    split_ifs <;> simp <;> grind
  rw [Graph.lap_eq,Matrix.sub_apply,diagonal_apply_ne _ lt.ne,zero_sub,Graph.adjacency,of_apply]
  rw [sum_congr rfl (fun a _ => term a)]
  rcases (h.off i j lt.ne).eq_or_lt with z | neg
  · rw [sum_eq_zero (fun a _ => by simp [z]),neg_zero,z]
  let u : ↥(upper A) := ⟨(i,j),mem_filter.mpr ⟨mem_univ _,lt,neg⟩⟩
  rw [sum_eq_single_of_mem (e.symm u) (mem_univ _)]
  · simp [u]
  intro b _ ne
  exact ite_eq_right (fun eq => ne (e.injective ((Subtype.ext eq).trans (e.apply_symm_apply u).symm)))

theorem matrix (h : Network A) (rows : ∀ i, shift A i = 0) (e : Fin q ≃ ↥(upper A)) :
    (graph A e).lap = A := by
  let G := graph A e
  have offdiag (i j) (ne : i ≠ j) : G.lap i j = A i j := by
    rcases ne.lt_or_gt with lt|gt
    · exact off h e lt
    rw [(lap_network G).symm,h.symm]
    exact off h e gt
  ext i j
  by_cases ne : i = j
  · subst j
    have same := (lap_shift G i).trans (rows i).symm
    unfold shift at same
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (A i) (mem_univ i)] at same
    have tail := sum_congr (s₁ := univ.erase i) rfl
      (fun j hj => offdiag i j (mem_erase.mp hj).1.symm)
    rw [tail] at same
    exact add_right_cancel same
  exact offdiag i j ne

theorem compressed (G : Graph n m) (e : Fin q ≃ ↥(upper G.lap)) :
    (graph G.lap e).lap = G.lap := matrix (lap_network G) (lap_shift G) e

theorem support_bound (G : Graph n m) : nnz G.lap ≤ n+2*m := by
  let d := (univ : Finset (Fin n)).image fun i => (i,i)
  let a := (univ : Finset (Fin m)).image fun i => (G.src i,G.dst i)
  let b := (univ : Finset (Fin m)).image fun i => (G.dst i,G.src i)
  refine le_trans (b := (d ∪ (a ∪ b)).card) (card_le_card ?_) ?_
  · rintro ⟨i,j⟩ p
    by_contra bad
    simp [d,a,b] at bad
    have ne : i ≠ j := by grind
    apply (mem_filter.mp p).2
    change G.lap i j = 0
    rw [G.lap_eq,Matrix.sub_apply,diagonal_apply_ne _ ne,Graph.adjacency,of_apply]
    rw [sum_eq_zero,sub_zero]
    intro t _
    have x : ¬(G.src t = i ∧ G.dst t = j) := by grind
    have y : ¬(G.dst t = i ∧ G.src t = j) := by grind
    split_ifs <;> simp <;> grind
  have d' : d.card ≤ n := card_image_le.trans (by simp)
  have a' : a.card ≤ m := card_image_le.trans (by simp)
  have b' : b.card ≤ m := card_image_le.trans (by simp)
  exact (card_union_le ..).trans (by have := card_union_le a b; omega)

theorem negative (G : Graph n m) {a : Fin m} (pos : 0 < G.weight a)
    (ne : G.src a ≠ G.dst a) : G.lap (G.src a) (G.dst a) < 0 := by
  rw [G.lap_eq,Matrix.sub_apply,diagonal_apply_ne _ ne,sub_lt_self_iff]
  unfold Graph.adjacency
  rw [of_apply]
  refine sum_pos' (fun e _ => ?_) ⟨a,mem_univ _,?_⟩
  · have := G.nonneg e
    split_ifs <;> positivity
  simp [ne,ne.symm,pos]

theorem connected (G : Graph n m) (conn : G.PositiveConnected) (e : Fin q ≃ ↥(upper G.lap)) :
    (graph G.lap e).PositiveConnected := by
  let H := graph G.lap e
  let R (x y : Fin n) := ∃ i, H.src i = x ∧ H.dst i = y ∧ 0 < H.weight i
  have edge {i j} (lt : i < j) (neg : G.lap i j < 0) : Relation.EqvGen R i j := by
    let p : ↥(upper G.lap) := ⟨(i,j),mem_filter.mpr ⟨mem_univ _,lt,neg⟩⟩
    refine .rel _ _ ⟨e.symm p,?_,?_,positive e _⟩
    · exact congrArg (fun u : ↥(upper G.lap) => u.val.1) (e.apply_symm_apply p)
    exact congrArg (fun u : ↥(upper G.lap) => u.val.2) (e.apply_symm_apply p)
  intro i j
  change Relation.EqvGen R i j
  induction conn i j with
  | rel i j base =>
    obtain ⟨a,rfl,rfl,h⟩ := base
    rcases lt_trichotomy (G.src a) (G.dst a) with lt|eq|gt
    · exact edge lt (negative G h lt.ne)
    · rw [eq]; exact .refl _
    exact .symm _ _ (edge gt (by rw [(lap_network G).symm]; exact negative G h gt.ne'))
  | refl i => exact .refl i
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ a b => exact .trans _ _ _ a b

theorem covers (h : Network A) (rows : ∀ i, shift A i = 0)
    (nonzero : ∀ i, ∃ j, A i j ≠ 0) (e : Fin q ≃ ↥(upper A)) (i : Fin n) :
    ∃ a, (graph A e).src a = i ∨ (graph A e).dst a = i := by
  by_contra! missing
  obtain ⟨j,ne⟩ := nonzero i
  apply ne
  rw [← matrix h rows e,Graph.lap,Matrix.mul_apply]
  exact sum_eq_zero fun a _ => by
    simp [Graph.incidence,(missing a).1.symm,(missing a).2.symm]

end
end GraphAlgorithms.Schur.Sparse
