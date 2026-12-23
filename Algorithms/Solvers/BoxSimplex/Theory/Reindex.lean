import Algorithms.Solvers.BoxSimplex.Theory.Convergence

/-! Permuting the simplex coordinates permutes the exact output of every
finite arithmetic run. This lets a client retain its physical column order
and avoid a gather or scatter at each saddle query. -/
noncomputable section
namespace RAMLib.BoxSimplex

variable {X Y : Type} [Fintype X] [Fintype Y]
    (σ : Equiv.Perm Y) (A : X → Y → ℝ) (b : Y → ℝ) (c : X → ℝ)
    (E : ℝ → ℝ) (a : ℝ)

def columns (i : X) := A i ∘ σ

def rename (p : Point X Y) : Point X Y := ⟨p.x,p.y ∘ σ⟩

def State.rename (s : State X Y) : State X Y := ⟨BoxSimplex.rename σ s.z,s.t ∘ σ⟩

variable (g z p : Point X Y) (t : Y → ℝ)

omit [Fintype X] in
private theorem roll_weight : weight (columns σ A) (t ∘ σ) = weight A t := by
  funext i
  exact Equiv.sum_comp σ (fun j => |A i j| * t j)

omit [Fintype X] in
private theorem roll_rx : rx (columns σ A) (rename σ z) = rx A z := by
  funext i
  simp only [rx,rename,roll_weight]

omit [Fintype X] in
private theorem roll_response :
    respond (columns σ A) (rename σ g) (rename σ z) (t ∘ σ) =
      rename σ (respond A g z t) := by
  simp only [respond,roll_rx,roll_weight]
  rfl

private theorem roll_update :
    update (columns σ A) (rename σ g) (rename σ z) E a (rename σ p) (t ∘ σ) =
      update A g z E a p t ∘ σ := by
  have f : factors (columns σ A) (rename σ g) (rename σ z) E a (rename σ p) =
      factors A g z E a p ∘ σ := rfl
  unfold update
  rw [f]
  funext j
  have eq : Entropy.mass (t ∘ σ) (factors A g z E a p ∘ σ) = Entropy.mass t (factors A g z E a p) :=
    Equiv.sum_comp σ (fun j => t j * factors A g z E a p j)
  simp only [Entropy.tilt,eq,Function.comp_apply]

private theorem roll_forward :
    forward (columns σ A) (rename σ g) (rename σ z) E a (t ∘ σ) =
      rename σ (forward A g z E a t) := by
  rw [forward,roll_response,roll_update,roll_response]
  rfl

private theorem roll_gradient :
    gradient (columns σ A) (b ∘ σ) c (rename σ z) = rename σ (gradient A b c z) := by
  have eq : (fun i => c i + ∑ j, columns σ A i j * (rename σ z).y j) =
      (fun i => c i + ∑ j, A i j * z.y j) :=
    funext fun i => congrArg (c i + ·) (Equiv.sum_comp σ (fun j => A i j * z.y j))
  rw [gradient,eq]
  rfl

private theorem roll_predict (s : State X Y) :
    predictAt (columns σ A) (b ∘ σ) c E (s.rename σ) =
      rename σ (predictAt A b c E s) := by
  change forward _ (gradient _ _ _ (rename σ s.z)) (rename σ s.z) E _ (s.z.y ∘ σ) = _
  rw [roll_gradient,roll_forward]
  rfl

private theorem roll_step (s : State X Y) :
    step (columns σ A) (b ∘ σ) c E (s.rename σ) = (step A b c E s).rename σ := by
  simp only [step,roll_predict,roll_gradient]
  simp only [State.rename,auxiliary,roll_forward,roll_update]

theorem solve_columns (n : ℕ) :
    solve (columns σ A) (b ∘ σ) c E n = rename σ (solve A b c E n) := by
  have eq : run (columns σ A) (b ∘ σ) c E n =
      ((run A b c E n).1.rename σ,rename σ (run A b c E n).2) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [run,ih]
      simp only [roll_step,roll_predict]
      rw [run]
      rfl
  rw [solve,eq]
  rfl

end RAMLib.BoxSimplex
