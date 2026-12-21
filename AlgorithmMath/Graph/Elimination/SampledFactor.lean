import AlgorithmMath.Graph.Elimination.Work

/-! Project the actual list of operations when the grounded vertex is
kept to the end. The resulting list is no larger than the draw count. -/
namespace GraphAlgorithms.Elim
open MatrixAlgorithms (Vec)
noncomputable section
open Finset GraphAlgorithms.Schur MatrixAlgorithms.SparseFactor
variable {n m : ℕ}

def project (e : Edit (n+1)) : Option (Edit n) :=
  if a : e.dst = 0 then none else
  if b : e.src = 0 then none else
    some ⟨e.dst.pred a,e.src.pred b,e.weight,fun eq => e.distinct (by
      simpa using congrArg Fin.succ eq)⟩

theorem project_column (A : Mat (n+1)) (k : Fin n) :
    (edits A k.succ).filterMap project = edits (restrict A) k := by
  rw [edits,edits,List.filterMap_filterMap,List.finRange_succ,List.filterMap_cons,
    List.filterMap_map]
  have zero : (record A k.succ 0).bind project = none := by
    unfold record
    split_ifs <;> simp [project]
  rw [zero]
  have eq (i : Fin n) : (record A k.succ i.succ).bind project =
      record (restrict A) k i := by
    by_cases e : i = k
    · simp [e,record]
    by_cases z : A i.succ k.succ = 0
    · simp [record,GraphAlgorithms.Schur.restrict,z,e]
    simp [record,e,z,project,coeff,GraphAlgorithms.Schur.restrict,Fin.pred_succ]
  exact congrArg (fun f => (List.finRange n).filterMap f) (funext eq)

theorem project_trace {A E : Mat (n+1)} {s : GraphAlgorithms.Schur.State (n+1)} {l : List (Fin (n+1))}
    (tr : Trace A l s E) {order : List (Fin n)} (ho : l = order.map Fin.succ) :
    Trace (restrict A) order ⟨restrict s.mat,s.ops.filterMap project⟩ (restrict E) := by
  induction tr generalizing order with
  | start =>
    have eq : order = [] := by simpa using ho.symm
    subst order
    exact Trace.start
  | step prev h k M loc ih =>
    cases order with
    | nil => simp at ho
    | cons i order =>
      obtain ⟨rfl,tail⟩ := List.cons.inj ho
      have away : ∀ j ∈ i :: order, Away (restrict M) j := by
        intro j hj a
        apply loc j.succ _ a.succ
        rw [tail,← List.map_cons]
        exact List.mem_map_of_mem hj
      simp only [restrict_add,restrict_separate,List.filterMap_append,project_column]
      exact (ih tail).step (restrict_network h) i (restrict M) away

def active (n : ℕ) := univ.image (@Fin.succ n)

theorem active_card (n : ℕ) : (active n).card = n := by
  rw [active,card_image_of_injective _ (Fin.succ_injective n),card_univ,Fintype.card_fin]

private theorem order_of_active (l : List (Fin (n+1))) (mem : ∀ i, i ∈ l ↔ i ∈ active n) :
    ∃ o : List (Fin n), l = o.map Fin.succ ∧ Complete o := by
  have yes : ∀ i ∈ l, i ≠ 0 := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp ((mem _).mp hi)
    exact Fin.succ_ne_zero _
  let f (j : { i // i ∈ l }) := j.val.pred (yes j.val j.property)
  refine ⟨l.attach.map f,?_,?_⟩
  · simp [List.map_map,Function.comp_def,f]
  intro j
  have hj : j.succ ∈ l := (mem _).mpr (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
  exact List.mem_map.mpr ⟨⟨j.succ,hj⟩,List.mem_attach _ _,Fin.pred_succ j⟩

variable (G : Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i)

/-- The auxiliary vertex can be isolated. In particular all zero shifts
give ordinary elimination of the original graph. -/
def setupNonneg (nn : ∀ i, 0 ≤ d i) (r : ℕ) (hr : 0 < r) :=
  initial (split (grounded G d nn) r hr)

def setup (r : ℕ) (hr : 0 < r) :=
  initial (split (grounded G d (fun i => (pos i).le)) r hr)

theorem setup_bounds (r : ℕ) (hr : 0 < r) :
    let s := setup G d pos r hr
    run (active n) s (fun z => (z.ops.filterMap project).length) ≤
      2 * (m+n : ℕ) * (r:ℝ) * (1 + Nat.clog 2 n) ∧
    run (active n) s (fun z => (z.batchBudget : ℝ)) ≤
      21 * n + (rate ((m+n)*r) : ℝ) * (2 * (m+n : ℕ) * r * (1 + Nat.clog 2 n)) := by
  let H := grounded G d (fun i => (pos i).le)
  have e := expected_setup H r hr (active n)
  have b := expected_batches H r hr (active n)
  rw [active_card] at e b
  exact ⟨(run_mono (fun z _ => by exact_mod_cast List.length_filterMap_le project z.ops)).trans
    e.2,b⟩

/-- Read the actual accumulated perturbation off a completed trace. -/
theorem Valid.projected (nn : ∀ i, 0 ≤ d i) {z : Store (n+1)} {o : List (Fin (n+1))} {D : Mat (n+1)}
    (v : Valid (grounded G d nn).lap o z D)
    (mem : ∀ i, i ∈ o ↔ i ∈ active n) :
    (z.ops.filterMap project).length ≤ z.draws ∧
      (∀ x, quad (system G d + restrict D) (MatrixAlgorithms.SparseFactor.run (transposed (z.ops.filterMap project)) x)
        = diagEnergy (fun i => z.diag i.succ) x) ∧
      ((∀ i, 0 < d i) → Small (system G d) (restrict D) → ∃ F : Factor n, F.ops = z.ops.filterMap project ∧
        (∀ i, F.pivot i = 2 * z.diag i.succ) ∧ Good F (system G d)) := by
  obtain ⟨order,eq,done⟩ := order_of_active o mem
  have tr := project_trace v.trace eq
  rw [restrict_grounded] at tr
  let b : GraphAlgorithms.Schur.State n := ⟨restrict z.state.mat,z.ops.filterMap project⟩
  have diag : pivots b = fun i => z.diag i.succ := by
    funext i
    have gone := v.gone i.succ ((mem _).mpr (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
    simp [b,pivots,GraphAlgorithms.Schur.restrict,Store.state,Store.mat,system,quiet_row gone]
  refine ⟨(List.length_filterMap_le _ _).trans v.edits_le,?_,?_⟩
  · intro x
    rw [← diag]; exact tr.factor_energy done x
  intro positive small
  obtain ⟨F,ops,piv,g⟩ := tr.preconditioner done small positive
  exact ⟨F,ops,fun i => by rw [piv]; exact congrArg (2 * ·) (congrFun diag i),g⟩

theorem Valid.completed {z : Store (n+1)} {o : List (Fin (n+1))} {D : Mat (n+1)}
    (v : Valid (grounded G d (fun i => (pos i).le)).lap o z D)
    (mem : ∀ i, i ∈ o ↔ i ∈ active n) :
    (z.ops.filterMap project).length ≤ z.draws ∧
      (∀ x, quad (system G d + restrict D) (MatrixAlgorithms.SparseFactor.run (transposed (z.ops.filterMap project)) x)
        = diagEnergy (fun i => z.diag i.succ) x) ∧
      (Small (system G d) (restrict D) → ∃ F : Factor n, F.ops = z.ops.filterMap project ∧
        (∀ i, F.pivot i = 2 * z.diag i.succ) ∧ Good F (system G d)) := by
  obtain ⟨len,eq,good⟩ := v.projected G d (fun i => (pos i).le) mem
  exact ⟨len,eq,good pos⟩

theorem Path.factor {r : ℕ} {hr : 0 < r} {z : Store (n+1)}
    (p : Path (active n) (setup G d pos r hr) z) :
    ∃ E : Mat n, (z.ops.filterMap project).length ≤ z.draws ∧
      (∀ x, quad (system G d + E) (MatrixAlgorithms.SparseFactor.run (transposed (z.ops.filterMap project)) x)
        = diagEnergy (fun i => z.diag i.succ) x) ∧
      (Small (system G d) E → ∃ F : Factor n, F.ops = z.ops.filterMap project ∧
        (∀ i, F.pivot i = 2 * z.diag i.succ) ∧ Good F (system G d)) := by
  obtain ⟨o,D,v,mem⟩ := p.split_finish (grounded G d (fun i => (pos i).le)) r hr
  exact ⟨restrict D,v.completed G d pos mem⟩

end
end GraphAlgorithms.Elim
