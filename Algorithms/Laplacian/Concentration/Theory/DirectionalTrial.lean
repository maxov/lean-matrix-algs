import Algorithms.Laplacian.Elimination.Theory.Incidence.Risk

/-! The variance estimate before taking the trace. For a direction chosen
before sampling, logarithmic replication controls its pairing with every
other vector. This does not allow choosing the first vector from the tape. -/
namespace GraphAlgorithms.Elim
open MatrixAlgorithms (Vec)
noncomputable section
open Finset Matrix GraphAlgorithms.Schur MatrixAlgorithms.SparseFactor
variable {n m r k : ℕ}

private theorem symmetric_error {l : List (Fin n)} {s : GraphAlgorithms.Schur.State n} {A E : Mat n}
    (trace : Trace A l s E) (last : Network s.mat) : ∀ i j, E i j = E j i := by
  induction trace with
  | start => simp
  | step prev h k D _ ih =>
    intro i j
    have same := last.symm i j
    simp only [Matrix.add_apply,(separate_network h k).symm i j,add_right_inj] at same
    rw [Matrix.add_apply,Matrix.add_apply,same,ih h]

private theorem action_bound {A : Graph (n+1) m} {U : Fin n → Vec (n+1)}
    (norm : Normalized A U) (x : Vec (n+1)) (D : Mat (n+1)) (v : Vec n) :
    (form D x (combine U v))^2 ≤
      actionSquare (fun _ : Fin 1 => x) U D * A.energy (combine U v) := by
  rw [norm]
  have eq : form D x (combine U v) = ∑ j, form D x (U j) * v j := by
    simp only [form,combine,mulVec_sum,mulVec_smul,dotProduct_sum,dotProduct_smul,
      smul_eq_mul,mul_comm]
  rw [eq]
  simpa [actionSquare] using sum_mul_sq_le_sq_mul_sq univ (fun j => form D x (U j)) v

/-- The symmetric error of the unscaled stored factor maps x to a vector
with dual energy norm at most ε times the input energy norm of x. -/
def Directional (A : Mat n) (x : Vec n) (ε : ℝ) (z : Store (n+1)) :=
  ∃ E : Mat n, (∀ i j, E i j = E j i) ∧
    (∀ v, quad (A+E) (MatrixAlgorithms.SparseFactor.run (transposed (z.ops.filterMap project)) v) =
      diagEnergy (fun i => z.diag i.succ) v) ∧
    ∀ y, (form E x y)^2 ≤ ε^2 * quad A x * quad A y

theorem directional_failure (G : Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i)
    (hr : 0 < r) (x : Vec n) (hx : 0 < quad (system G d) x) {ε : ℝ} (he : 0 < ε) :
    Elim.run (active n) (setup G d pos r hr)
      (fun z => failureIndicator (Directional (system G d) x ε z)) ≤
        2 * harmonic n / (r * ε^2) := by
  obtain ⟨U,norm,span⟩ := coordinates G d pos
  let A := grounded G d (fun i => (pos i).le)
  let X : Fin 1 → Vec (n+1) := fun _ : Fin 1 => Fin.cons (0:ℝ) x
  let f := fun z : Store (n+1) => failureIndicator (Directional (system G d) x ε z)
  have mass_eq : mass X (split A r hr) = quad (system G d) x := by
    simp only [mass,Fin.sum_univ_one,X,Graph.energy,split_lap]
    change quad A.lap (Fin.cons 0 x) = _
    unfold A
    rw [← restrict_energy,restrict_grounded]
  have bound : Elim.run (active n) (setup G d pos r hr)
      (fun z => (r * (ε^2 * quad (system G d) x)) * f z) ≤
        2 * harmonic (active n).card * mass X (split A r hr) := by
    apply action_variance X norm hr
    intro z l D valid mem
    have nn : 0 ≤ actionSquare X U D := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    by_cases h : actionSquare X U D ≤ ε^2 * quad (system G d) x
    · have ok : Directional (system G d) x ε z := by
        have sym := symmetric_error valid.trace (system_network _ _ valid.nonneg)
        refine ⟨restrict D,fun i j => sym i.succ j.succ,(valid.completed G d pos mem).2.1,?_⟩
        intro y
        obtain ⟨v,eq⟩ := span y
        have b := (action_bound norm (Fin.cons 0 x) D v).trans
          (mul_le_mul_of_nonneg_right h (Graph.energy_nonneg _ _))
        rw [eq,grounded_energy,← system_energy] at b
        have e : form (restrict D) x y = form D (Fin.cons 0 x) (Fin.cons 0 y) := by
          simp [form, mulVec, dotProduct, Fin.sum_univ_succ, GraphAlgorithms.Schur.restrict]
        rw [e]
        exact b
      simpa [f,failureIndicator,ok] using mul_nonneg (Nat.cast_nonneg r) nn
    have ff : f z ≤ 1 := by unfold f failureIndicator; split <;> norm_num
    exact (mul_le_of_le_one_right (by positivity) ff).trans
      (mul_le_mul_of_nonneg_left (not_le.mp h).le (Nat.cast_nonneg r))
  rw [run_scale,active_card,mass_eq] at bound
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hx
  simpa only [f,mul_assoc,mul_left_comm,mul_comm] using bound

namespace Incidence

/-- With 8k(1+clog₂ n) copies, failure is at most 1/k for a single
prescribed direction. The simultaneous theorem needs more copies. -/
theorem directional_trial (B : Bins) (G : Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i)
    (x : Vec n) (hx : 0 < quad (system G d) x) (hk : 0 < k) :
    let r := 8 * k * (1 + Nat.clog 2 n)
    let hr : 0 < r := by unfold r; positivity
    trial B G d pos hr (fun w =>
      failureIndicator (Directional (system G d) x (1/2) (outcome G d pos hr w))) ≤ 1 / k := by
  intro r hr
  rw [trial_law B G d pos hr (fun z => failureIndicator (Directional (system G d) x (1/2) z))]
  refine (directional_failure G d pos hr x hx (by norm_num : (0:ℝ) < 1/2)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  unfold r
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right (harmonic_log n) (Nat.cast_nonneg k)]

end Incidence
end
end GraphAlgorithms.Elim
