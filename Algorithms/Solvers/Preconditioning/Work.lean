import Algorithms.Solvers.Preconditioning.Loop

/-! Uniform execution, including setup and halt. Correctness of the
iterate is unconditional. Error estimates use a separate solution and
contraction assumption and need no extra inputs to the program. -/
namespace MatrixAlgorithms.Preconditioned
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Operator
open Richardson (Contract l2 convergence)
noncomputable section

variable {F G : Shape} (A : Family F) (B : Family G) (reuse : Bool)
    (z : Input F G) {w : ℕ}

theorem solve_run (pc : (program A B reuse).size < 2^w)
    (room : correction A.toStorage B.toStorage reuse z+z.n < 2^w) (fit : InputFits w ((enc A.toStorage B.toStorage).encode z)) :
    ∃ t, ExecutesSlice (M := real) w ((program A B reuse).program 0)
      (.initList (.inl 0) ((enc A.toStorage B.toStorage).encode z)) (vectorEnc.encode (solve A B z)) t ∧
      t ≤ budget A B z := by
  have count : z.k < 2^w := of_decide_eq_true (fit.2 (.inl z.k) (by rw [layout A.toStorage B.toStorage]; simp))
  obtain ⟨d,t,setupRun,⟨n,le,run⟩,_,out,_⟩ := program_spec A B reuse z
    (s := initial ((enc A.toStorage B.toStorage).encode z)) rfl (initial_slice _) room count
  exact ⟨_,out.halt (setupRun.seq run) pc,by unfold budget; omega⟩

def width := Cslib.WordRAM.logWidth 8 (extent A.toStorage B.toStorage z + (program A B reuse).size)

theorem space (hw : width A B reuse z ≤ w) :
    (program A B reuse).size < 2^w ∧ correction A.toStorage B.toStorage reuse z+z.n < 2^w := by
  have h := (space_of_width hw).2
  have off := offsets A.toStorage B.toStorage reuse z
  have eq : image A B z = extent A.toStorage B.toStorage z+1 := rfl
  constructor <;> omega

theorem solve_uniform :
    UniformComputableInTime (enc A.toStorage B.toStorage) vectorEnc (solve A B) (fun z _ => budget A B z)
      (fun z w => width A B reuse z ≤ w) := by
  refine ⟨24,(program A B reuse).program 0,fun z _ =>
    ⟨InputFits.exists_ge _ _,solve A B z,rfl,fun w hw => ?_⟩⟩
  exact solve_run A B reuse z (space A B reuse z hw).1 (space A B reuse z hw).2

theorem solve_approx (hw : width A B reuse z ≤ w) (fit : InputFits w ((enc A.toStorage B.toStorage).encode z)) :
    ∃ (v : Vec z.n) (t : ℕ), ExecutesSlice (M := real) w ((program A B reuse).program 0)
        (.initList (.inl 0) ((enc A.toStorage B.toStorage).encode z)) (vectorEnc.encode (List.ofFn v)) t ∧
      t ≤ budget A B z ∧ ∀ x ρ, A.action z.a x = z.b →
        Contract (A.action z.a) (B.action z.d) z.rate ρ →
        l2 (v-x) ≤ ρ^z.k * l2 (z.x-x) := by
  obtain ⟨pc,room⟩ := space A B reuse z hw
  obtain ⟨t,run,bound⟩ := solve_run A B reuse z pc room fit
  exact ⟨iterate A B z z.k,t,run,bound,fun x ρ sol h =>
    convergence (A.action z.a) (B.action z.d) z.b z.x x z.rate ρ sol h z.k⟩

/-- Charge the actual query prices on the trajectory. A caller can use
`envelope` to replace them by any proved per-call bounds. -/
theorem solve_work {size : Input F G → ℕ} {g : ℕ → ℕ} {c : ℕ}
    (pos : 0 < c) (bound : ∀ z, budget A B z ≤ c*g (size z)) :
    UniformComputableInO (enc A.toStorage B.toStorage) vectorEnc (solve A B) size g
      (fun z w => width A B reuse z ≤ w) :=
  ⟨_,solve_uniform A B reuse,c,0,pos,fun z _ _ _ _ _ => bound z⟩

/-- A uniform logarithmic word bound with no prescribed iteration schedule. -/
theorem solve_log (size : Input F G → ℕ) {c : ℕ} (pos : 0 < c)
    (pc : (program A B reuse).size < 2^8)
    (room : ∀ z, correction A.toStorage B.toStorage reuse z+z.n ≤ 16*size z+15)
    (time : ∀ z, budget A B z ≤ c*size z) :
    UniformComputableInOLogWord (enc A.toStorage B.toStorage) vectorEnc (solve A B) size id := by
  apply UniformComputableInOLogWord.of_program (k := 8) (c := c)
    ((program A B reuse).program 0) (by decide) pos
  intro z w hw fit
  obtain ⟨wide,enough⟩ := space_of_width hw
  obtain ⟨t,run,cost⟩ := solve_run A B reuse z
    (pc.trans_le (Nat.pow_le_pow_right (by decide) wide)) ((room z).trans_lt enough) fit
  exact ⟨t,run,cost.trans (time z)⟩

end
end MatrixAlgorithms.Preconditioned
