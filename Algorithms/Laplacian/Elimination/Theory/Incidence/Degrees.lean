import Algorithms.Laplacian.Elimination.Theory.Incidence.History
import Algorithms.Laplacian.Concentration.Theory.LowDegree

/-! Update the live degree counters without traversing the history on
each proposal. A removed incidence becomes stale in its other row.
Only rejected fill loops reduce the total number of live incidences. -/
namespace GraphAlgorithms.Elim.Low
open Finset
noncomputable section
variable {n m r : ℕ} {V : Finset (Fin n)} {a : Store n} {k : Fin n}

def Closed (V : Finset (Fin n)) (a : Store n) := ∀ j ∉ V, Quiet a.edges j

theorem closed_start (G : Graph n m) (hr : 0 < r) :
    Closed (active n) (lapStart G r hr) := by
  intro j hj
  cases j using Fin.cases with
  | succ i => exact (hj (mem_image.mpr ⟨i,mem_univ _,rfl⟩)).elim
  | zero =>
    intro e he
    let A := Schur.grounded G 0 (fun _ => le_rfl)
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp (show e ∈ split A r hr from he)
    unfold copies at h
    split at h
    next pos =>
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
      cases i using Fin.addCases <;> simp [A,Schur.grounded,touches] at pos ⊢
      intro _; exact ⟨Ne.symm (Fin.succ_ne_zero _),Ne.symm (Fin.succ_ne_zero _)⟩
    simp at h

theorem Closed.next (h : Closed V a) (t : Tape (degree a.edges k)) :
    Closed (V.erase k) (a.step k t) := by
  intro i hi
  exact update_quiet _ _ _ _ (or_iff_not_imp_left.mpr fun ne =>
    h i fun hv => hi (mem_erase.mpr ⟨ne,hv⟩))

def total (L : Bag n) := ∑ j, degree L j

theorem Closed.sum (h : Closed V a) : (∑ i ∈ V, degree a.edges i) = total a.edges := by
  apply sum_subset (subset_univ V)
  intro i _ hi
  have eq : star a.edges i = [] := List.filter_eq_nil_iff.mpr fun e he => by simp [h i hi e he]
  simp [degree,eq]

theorem degree_add (A B : Bag n) (j : Fin n) :
    degree (A ++ B) j = degree A j + degree B j := by simp [degree,star]

theorem total_add (A B : Bag n) : total (A ++ B) = total A + total B := by
  simp only [total,degree_add,sum_add_distrib]

theorem total_eq (L : Bag n) :
    total L = (L.map fun e => if e.a = e.b then 0 else 2).sum := by
  induction L with
  | nil => simp [total,degree,star]
  | cons e L ih =>
    rw [← List.singleton_append,total_add,ih,List.singleton_append,List.map_cons,List.sum_cons]
    congr 1
    by_cases h : e.a = e.b
    · simp [total,degree,star,touches,h]
    have eq (j : Fin n) : degree [e] j =
        (if j = e.a then 1 else 0) + (if j = e.b then 1 else 0) := by
      simp only [degree,star,List.filter_cons,touches,decide_eq_true_eq]
      split_ifs <;> grind
    simp [total,eq,sum_add_distrib,h]

theorem part (L : Bag n) (k i : Fin n) :
    degree L i = degree (star L k) i + degree (rest L k) i := by
  rw [← degree_add]
  exact ((partition L k).filter (touches i)).length_eq.symm

def count {d : ℕ} (f : Fin d → Fin n) (i : Fin n) (b : ℕ) :=
  ∑ j : Fin d, if j.val < b ∧ f j = i then 1 else 0

def loops {d : ℕ} (f g : Fin d → Fin n) (b : ℕ) :=
  ∑ j : Fin d, if j.val < b ∧ f j = g j then 2 else 0

theorem removed (L : Bag n) (k i : Fin n) (ne : i ≠ k) :
    degree (star L k) i = count (endpoint L k) i (degree L k) := by
  have eq (l : Bag n) : degree l i = (l.map fun e => if touches i e then 1 else 0).sum := by
    induction l <;> simp_all [degree,star,List.filter_cons]
    split <;> simp_all [add_comm]
  rw [eq,← Fin.sum_univ_fun_getElem]
  unfold count
  refine sum_congr rfl fun j _ => ?_
  have h := (List.mem_filter.mp ((star L k).get_mem j)).2
  simp only [List.get_eq_getElem,touches,decide_eq_true_eq] at h
  simp only [endpoint,other,List.get_eq_getElem,touches,decide_eq_true_eq]
  split_ifs <;> grind

theorem decrease (L : Bag n) (k : Fin n) (t : Tape (degree L k)) :
    total (update L k t) +
      loops (fun i => (draw L k (t i)).a) (fun i => (draw L k (t i)).b) (degree L k) =
      total L := by
  have split : total L = total (star L k) + total (rest L k) := by
    unfold total
    exact (sum_congr rfl fun i _ => part L k i).trans sum_add_distrib
  have full : total (star L k) = 2 * degree L k := by
    rw [total_eq,← Fin.sum_univ_fun_getElem]
    have one (i : Fin (star L k).length) :
        (if (star L k)[i.val].a = (star L k)[i.val].b then 0 else 2) = (2:ℕ) := by
      have h := (List.mem_filter.mp ((star L k).get_mem i)).2
      simp only [touches,decide_eq_true_eq,List.get_eq_getElem] at h
      exact ite_eq_right h.1
    simp [one,degree,mul_comm]
  have batch_sum : total (batch L k t) +
      loops (fun i => (draw L k (t i)).a) (fun i => (draw L k (t i)).b) (degree L k) =
        2 * degree L k := by
    rw [total_eq,batch,List.map_ofFn,Fin.sum_ofFn,loops,← sum_add_distrib]
    refine (sum_congr rfl (g := fun _ => 2) fun j _ => ?_).trans (by simp [mul_comm])
    simp only [Function.comp_apply,j.isLt,true_and]
    split <;> simp
  rw [update,total_add,split,full,add_assoc,batch_sum,add_comm]

end
end GraphAlgorithms.Elim.Low
