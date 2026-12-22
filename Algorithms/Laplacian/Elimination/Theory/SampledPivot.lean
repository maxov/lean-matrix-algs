import Algorithms.Laplacian.Sampling.Clique.Theory.Batch
import Algorithms.Laplacian.Schur.Theory.Ground

/-! Elimination with a sampled multigraph in place of the exact fill.
The matrix interpretation and the error sum are proof objects. -/
namespace GraphAlgorithms.Elim
open MatrixAlgorithms (Vec)
noncomputable section
open Matrix Finset GraphAlgorithms.Schur MatrixAlgorithms.SparseFactor
variable {n m : ℕ}

def batchCost (n : ℕ) := 21 + n * (87 + 62 * Nat.clog 2 n)

structure Store (n : ℕ) where
  edges : Bag n
  diag : Vec n
  ops : List (Edit n)
  draws : ℕ
  batchBudget : ℕ

def initial (L : Bag n) : Store n := ⟨L,0,[],0,0⟩

namespace Store
variable (s : Store n) (k : Fin n)

def mat := system (graph s.edges) s.diag
def state : GraphAlgorithms.Schur.State n := ⟨s.mat,s.ops⟩

/-- A copy contributes once to the pivot. -/
def pivot := s.diag k + GraphAlgorithms.CliqueSample.total (weights s.edges k)
def incident (i : Fin n) :=
  ∑ j, if endpoint s.edges k j = i then weights s.edges k j else 0

theorem incident_eq (i : Fin n) : s.incident k i = weight s.mat k i :=
  (listed _ _ _ _).symm

theorem pivot_eq : s.pivot k = s.mat k k := by
  have eq : ∑ i, s.incident k i = GraphAlgorithms.CliqueSample.total (weights s.edges k) := by
    unfold incident
    rw [sum_comm]
    simp [GraphAlgorithms.CliqueSample.total]
  rw [pivot,← eq]
  simp only [incident_eq,weight_sum,mat,system_shift]
  ring

def emit (i : Fin n) : Option (Edit n) :=
  if h : i = k then none else
  if s.incident k i = 0 then none else some ⟨i,k,s.incident k i / s.pivot k,h⟩

theorem emit_eq (i : Fin n) (h : Network s.mat) :
    s.emit k i = record s.mat k i := by
  by_cases eq : i = k
  · simp [emit,record,eq]
  simp [emit,record,incident_eq,pivot_eq,weight,Ne.symm eq,eq,coeff,h.symm k i,neg_div]

def neighbors := (univ.image (endpoint s.edges k)).sort (· ≤ ·)
def column := (neighbors s k).filterMap (s.emit k)

theorem column_size : (s.column k).length ≤ degree s.edges k :=
  (List.length_filterMap_le _ _).trans (by
    simp only [neighbors,Finset.length_sort]
    exact card_image_le.trans (by simp))

theorem column_eq (h : Network s.mat) : s.column k = edits s.mat k := by
  have all : neighbors s k =
      (List.finRange n).filter (fun i => decide (i ∈ univ.image (endpoint s.edges k))) := by
    refine List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ (· ≤ ·))
      ((List.pairwise_le_finRange n).filter _) ?_
    apply List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _)
      ((List.nodup_finRange n).filter _)
    ext i
    simp
  rw [column,all,edits,← show s.emit k = record s.mat k from funext (fun i => s.emit_eq k i h)]
  generalize List.finRange n = l
  induction l with
  | nil => simp
  | cons i l ih =>
    by_cases mem : i ∈ univ.image (endpoint s.edges k)
    · simp only [List.filter_cons,decide_eq_true_eq,ite_eq_left mem,List.filterMap_cons,ih]
    have z : s.incident k i = 0 := sum_eq_zero fun j hj =>
      ite_eq_right (fun e => mem (mem_image.mpr ⟨j,hj,e⟩))
    have skip : s.emit k i = none := by
      unfold emit
      split <;> rfl
    simp only [List.filter_cons,decide_eq_true_eq,ite_eq_right mem,List.filterMap_cons,ih,skip]

def step (t : Tape (degree s.edges k)) : Store n :=
  ⟨update s.edges k t, Function.update s.diag k (s.pivot k),
    s.ops ++ s.column k,s.draws + degree s.edges k,
    s.batchBudget + batchCost (degree s.edges k)⟩

def delta (t : Tape (degree s.edges k)) := (s.step k t).mat - separate s.mat k

theorem local_error (h : Network s.mat) (t : Tape (degree s.edges k))
    (i : Fin n) (hi : i = k ∨ Quiet s.edges i) : Away (s.delta k t) i := by
  have row (j) : (s.step k t).mat i j = separate s.mat k i j := by
    have eq : (s.step k t).mat i j =
        diagonal (Function.update s.diag k (s.pivot k)) i j := by
      simp only [mat,system,step,Matrix.add_apply,quiet_row (update_quiet _ _ t i hi),add_zero]
    rw [eq,pivot_eq]
    by_cases e : i = k
    · subst i; simp [separate,diagonal_apply,eq_comm]
    have q := hi.resolve_left e
    simp [separate,schur,mat,system,diagonal_apply,e,quiet_row q]
  have sym (j) : (s.step k t).mat j i = (s.step k t).mat i j :=
    congrArg (fun A => A i j) (system_symm (graph (s.step k t).edges) (s.step k t).diag)
  intro j
  simp only [delta,Matrix.sub_apply,sym j,(separate_network h k).symm j i,row,sub_self,and_self]

end Store

structure Valid (A : Mat n) (l : List (Fin n)) (s : Store n) (E : Mat n) : Prop where
  trace : Trace A l s.state E
  nonneg : ∀ i, 0 ≤ s.diag i
  gone : ∀ i ∈ l, Quiet s.edges i
  edits_le : s.ops.length ≤ s.draws

theorem start (L : Bag n) : Valid (graph L).lap [] (initial L) 0 := by
  refine ⟨?_, fun _ => le_rfl, by simp,le_rfl⟩
  change Trace _ [] ⟨diagonal (fun _ => 0) + (graph L).lap,[]⟩ 0
  rw [diagonal_zero,zero_add]
  exact Trace.start

variable {A E : Mat n} {l : List (Fin n)} {s : Store n}

theorem Valid.next (v : Valid A l s E) (k : Fin n) (t : Tape (degree s.edges k)) :
    Valid A (k::l) (s.step k t) (E + s.delta k t) := by
  have h : Network s.mat := system_network _ _ v.nonneg
  have alt (i) (hi : i ∈ k::l) : i = k ∨ Quiet s.edges i :=
    (List.mem_cons.mp hi).imp_right (v.gone i)
  refine ⟨?_,?_,fun i hi => update_quiet _ _ _ i (alt i hi),?_⟩
  · have tr := v.trace.step h k (s.delta k t) (fun i hi => s.local_error k h t i (alt i hi))
    change Trace A _ ⟨(s.step k t).mat,s.ops ++ s.column k⟩ _
    rw [s.column_eq k h]
    simpa only [Store.state,Store.delta,add_sub_cancel] using tr
  · intro i
    by_cases e : i = k
    · simpa [Store.step,e,Store.pivot_eq] using h.diag k
    simpa [Store.step,e] using v.nonneg i
  · simp only [Store.step,List.length_append]
    exact Nat.add_le_add v.edits_le (s.column_size k)

end
end GraphAlgorithms.Elim
