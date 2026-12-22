import Algorithms.Laplacian.Schur.Theory.Error

/-! Add a single ground vertex to a shifted graph. Restricting perturbations
and pivots to the other vertices preserves the error bound. -/
namespace GraphAlgorithms.Schur
noncomputable section
open MatrixAlgorithms (Vec)
open Matrix Finset MatrixAlgorithms.SparseFactor
variable {n m : ℕ} (G : Graph n m) (d : Vec n) (hd : ∀ i, 0 ≤ d i)

/-- Index 0 is ground. The last n edges carry the diagonal shifts. -/
def grounded : Graph (n+1) (m+n) where
  src := Fin.append (fun i => (G.src i).succ) Fin.succ
  dst := Fin.append (fun i => (G.dst i).succ) (fun _ : Fin n => 0)
  weight := Fin.append G.weight d
  nonneg := by
    intro e
    cases e using Fin.addCases <;> simp [G.nonneg,hd]

def restrict (A : Mat (n+1)) : Mat n := A.submatrix Fin.succ Fin.succ

theorem restrict_grounded : restrict (grounded G d hd).lap = system G d := by
  ext i j
  simp only [restrict, submatrix_apply, system, Matrix.add_apply, Graph.lap, Matrix.mul_apply,
    Matrix.transpose_apply, Graph.incidence, of_apply]
  rw [Fin.sum_univ_add]
  simp [grounded,diagonal_apply,ite_mul,mul_ite,add_comm]
  split
  · subst j; rfl
  · rfl

theorem restrict_schur (A : Mat (n+1)) (k : Fin n) :
    restrict (schur A k.succ) = schur (restrict A) k := rfl

theorem restrict_separate (A : Mat (n+1)) (k : Fin n) :
    restrict (separate A k.succ) = separate (restrict A) k := by
  ext i j
  simp [restrict,separate,schur]

theorem restrict_energy (A : Mat (n+1)) (x : Vec n) :
    quad (restrict A) x = quad A (Fin.cons 0 x) := by
  simp [quad, mulVec, dotProduct, Fin.sum_univ_succ, restrict]

theorem grounded_energy (x : Vec n) :
    (grounded G d hd).energy (Fin.cons 0 x) = diagEnergy d x + G.energy x := by
  rw [← system_energy, ← restrict_grounded G d hd, restrict_energy]
  rfl

theorem restrict_small {E : Mat (n+1)} (h : Small (grounded G d hd).lap E) :
    Small (system G d) (restrict E) := by
  intro x
  rw [← restrict_grounded G d hd, restrict_energy, restrict_energy]
  exact h _

theorem restrict_network {A : Mat (n+1)} (h : Network A) : Network (restrict A) := by
  refine ⟨fun i j => h.symm _ _,fun i j ne => h.off _ _ (by simpa),?_⟩
  intro i
  have g := h.ground i.succ
  rw [shift,Fin.sum_univ_succ] at g
  change 0 ≤ ∑ j : Fin n, A i.succ j.succ
  linarith only [g,h.off i.succ 0 (Fin.succ_ne_zero i)]

theorem restrict_add (A B : Mat (n+1)) : restrict (A+B) = restrict A + restrict B := rfl

/-- If the ground is left in place, the same pivot choices and restricted
updates generate a trace on the smaller shifted system. -/
theorem restrict_trace {A E : Mat (n+1)} {s : State (n+1)} {l : List (Fin (n+1))}
    (tr : Trace A l s E) {order : List (Fin n)} (horder : l = order.map Fin.succ) :
    ∃ ops, Trace (restrict A) order ⟨restrict s.mat,ops⟩ (restrict E) := by
  induction tr generalizing order with
  | start =>
    have eq : order = [] := by simpa using horder.symm
    subst order
    exact ⟨[],Trace.start⟩
  | step prev h k M loc ih =>
    cases order with
    | nil => simp at horder
    | cons i order =>
      obtain ⟨rfl,tail⟩ := List.cons.inj horder
      obtain ⟨ops,sub⟩ := ih tail
      have away : ∀ j ∈ i :: order, Away (restrict M) j := by
        intro j hj a
        apply loc j.succ _ a.succ
        rw [tail,← List.map_cons]
        exact List.mem_map_of_mem hj
      have step := sub.step (restrict_network h) i (restrict M) away
      simp only [restrict_add, restrict_separate]
      exact ⟨_,step⟩

theorem grounded_preconditioner (pos : ∀ i, 0 < d i)
    {E : Mat (n+1)} {s : State (n+1)} {order : List (Fin n)}
    (tr : Trace (grounded G d hd).lap (order.map Fin.succ) s E) (done : Complete order)
    (small : Small (grounded G d hd).lap E) :
    ∃ F : Factor n, (∀ i, F.pivot i = 2 * pivots s i.succ) ∧ Good F (system G d) := by
  obtain ⟨ops,sub⟩ := restrict_trace tr (order := order) rfl
  rw [restrict_grounded] at sub
  obtain ⟨F,_,p,g⟩ := sub.preconditioner done (restrict_small G d hd small) pos
  exact ⟨F,p,g⟩

end
end GraphAlgorithms.Schur
