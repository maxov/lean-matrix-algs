import MatrixAlgorithms.Preconditioners

/-! Short schedules, zero dimension, and a nonidentity preconditioner
on a sparse system with two entries at the same coordinate. -/
namespace MatrixAlgorithms.Preconditioned
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib Operator
open scoped Matrix
noncomputable section

variable {F G : Shape} (A : Family F) (B : Family G) (z : Input F G)

theorem zero_iterations (h : z.k = 0) : solve A B z = List.ofFn z.x ∧ budget A B z = 23 := by
  simp [solve,iterate,richardson,budget,fees,h]

theorem zero_dimension (h : z.n = 0) : solve A B z = List.ofFn z.x := by
  have : IsEmpty (Fin z.n) := h ▸ inferInstanceAs (IsEmpty (Fin 0))
  exact congrArg List.ofFn (Subsingleton.elim _ _)

theorem one (h : z.k = 1) : solve A B z = List.ofFn (step A B z z.x) := by
  rw [solve,h]; rfl

theorem two (h : z.k = 2) : solve A B z = List.ofFn (step A B z (step A B z z.x)) := by
  rw [solve,h]; rfl

example {n : ℕ} (b x : Vec n) : richardson id id b x 1 1 = b := by
  simp [richardson]
example {n : ℕ} (b x : Vec n) : richardson id id b x 1 2 = b := by
  simp [richardson,Function.iterate_succ_apply']
example (k : ℕ) (x b : Vec 0) : richardson id id b x 1 k = x := Subsingleton.elim _ _

def duplicate : SparseInput :=
  ⟨1,⟨2,fun _ => 0,fun _ => 0,fun _ => 1⟩,⟨rfl,fun _ => 1/2⟩,0,fun _ => 6,1,2⟩

private theorem step_value (x : Vec duplicate.n) : step triples diagonal duplicate x = fun _ => 3 := by
  change (fun i : Fin 1 => (step triples diagonal duplicate x) i) = (fun _ => 3)
  funext i
  let y : Vec 1 := x
  change y i + 1 * (Matrix.diagonal (fun _ : Fin 1 => (1/2 : ℝ)) *ᵥ
    ((fun _ : Fin 1 => (6 : ℝ)) - (COO.mk (fun _ : Fin 2 => (0 : Fin 1)) (fun _ => (0 : Fin 1))
      (fun _ => 1)).matrix *ᵥ y)) i = 3
  fin_cases i
  rw [Matrix.mulVec_diagonal,Pi.sub_apply,COO.mul_apply,Fin.sum_univ_two]
  simp
  ring

theorem duplicate_run (reuse : Bool) :
    ∃ t, ExecutesSlice (M := real) 8 ((program triples diagonal reuse).program 0)
      (.initList (.inl 0) ((enc triples diagonal).encode duplicate)) [.inl 1,.inr 3] t ∧ t ≤ 241 := by
  have room := (sparse_room reuse duplicate).trans_lt (by decide : 6*1+3*2+11 < 2^8)
  have fit : InputFits 8 ((enc triples diagonal).encode duplicate) := by
    constructor
    · decide
    change ∀ v ∈ ([.inl 1,.inr 0,.inl 1,.inr 6,.inl 9,.inl 2,.inl 0,.inl 0,.inl 2,.inl 0,
      .inl 0,.inl 2,.inr 1,.inr 1,.inr 1,.inl 2,.inl 2,.inl 1,.inr (1/2)] : Cells),
      admissible 8 v = true
    simp [admissible]
  obtain ⟨t,run,cost⟩ := solve_run triples diagonal reuse duplicate (by cases reuse <;> decide) room fit
  rw [two triples diagonal duplicate rfl,step_value] at run
  exact ⟨t,run,cost.trans (sparse_time duplicate)⟩

end
end MatrixAlgorithms.Preconditioned
