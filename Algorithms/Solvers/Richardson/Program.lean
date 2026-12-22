import Algorithms.Matrix.Operator.Plans
import Algorithms.Solvers.Richardson.Loop

/-!
# Richardson iteration on composed operators

`solve_eq` identifies the result. The callable proof is in
`Algorithms.Solvers.Richardson.Loop`. Use `solve_run` with `Fits` for a bound
on the actual trajectory, `solve_time` for query envelopes and `solve_work`
for a uniform asymptotic bound. Only `convergence` needs contraction.
-/
namespace MatrixAlgorithms.Solver
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel Operator
open Preconditioned (Input)
noncomputable section

variable {F G : Shape} (A : Plan F) (B : Plan G) (z : Input F G) {w : ℕ}

/-- A square system with a supplied diagonal preconditioner. -/
abbrev diagonalProblem {n : ℕ} (a : F n n) (p x b : Vec n) (η : ℝ) (k : ℕ) : Input F Diag :=
  ⟨n,a,⟨rfl,p⟩,x,b,η,k⟩

theorem solve_eq : solve A B z =
    List.ofFn (richardson (A.action z.a) (B.action z.d) z.b z.x z.rate z.k) := rfl

theorem convergence (target : Vec z.n) (ρ : ℝ) (sol : A.action z.a target = z.b)
    (contract : Richardson.Contract (A.action z.a) (B.action z.d) z.rate ρ) :
    Richardson.l2 (iterate A B z z.k - target) ≤ ρ^z.k * Richardson.l2 (z.x-target) :=
  Richardson.convergence _ _ z.b z.x target z.rate ρ sol contract z.k

def width := Cslib.WordRAM.logWidth 8 (limit A B z + z.k + (program A B).size)
def Fits (w : ℕ) := width A B z ≤ w ∧ InputFits w ((encoding A B).encode z)

theorem exists_width : ∃ w, Fits A B z w := InputFits.exists_ge _ _

def ReturnsWithin (w cost : ℕ) :=
  ∃ t, ExecutesSlice (M := real) w ((program A B).program 0)
    (.initList (.inl 0) ((encoding A B).encode z)) (vectorEnc.encode (solve A B z)) t ∧ t ≤ cost

theorem run_at (labels : (program A B).size < 2^w) (room : limit A B z < 2^w)
    (count : z.k < 2^w) : ReturnsWithin A B z w (budget A B z) := by
  obtain ⟨_,⟨_,time,exec⟩,out,_⟩ := call A B z (w := w)
    (s := initial ((encoding A B).encode z)) rfl (initial_slice _) room count
  exact ⟨_,out.halt exec labels,Nat.add_le_add_right time 1⟩

theorem run (fit : Fits A B z w) : ReturnsWithin A B z w (budget A B z) := by
  have size := (space_of_width fit.1).2
  exact run_at A B z (by omega) (by omega) (by omega)

theorem uniform :
    UniformComputableInTime (encoding A B) vectorEnc (solve A B)
      (fun z _ => budget A B z) (fun z w => width A B z ≤ w) :=
  ⟨24,(program A B).program 0,fun z _ =>
    ⟨exists_width A B z,solve A B z,rfl,fun _ wide fit => run A B z ⟨wide,fit⟩⟩⟩

/-- Bound queries only where they occur. -/
theorem envelope {T U : ℕ} (ha : ∀ i < z.k, A.cost z.a (iterate A B z i) ≤ T)
    (hb : ∀ i < z.k, B.cost z.d (z.b-A.action z.a (iterate A B z i)) ≤ U) :
    budget A B z ≤ z.k*(T+U+21*z.n+33)+23 := by
  apply Nat.add_le_add_right
  unfold fees
  rw [← Finset.card_range z.k,← smul_eq_mul,← Finset.sum_const,Finset.card_range]
  apply Finset.sum_le_sum
  intro i hi
  have := ha i (Finset.mem_range.mp hi)
  have := hb i (Finset.mem_range.mp hi)
  unfold price
  omega

theorem solve_time (fit : Fits A B z w) {T U : ℕ} (ha : ∀ x, A.cost z.a x ≤ T)
    (hb : ∀ x, B.cost z.d x ≤ U) :
    ReturnsWithin A B z w (z.k*(T+U+21*z.n+33)+23) := by
  obtain ⟨t,exec,le⟩ := run A B z fit
  exact ⟨t,exec,le.trans (envelope A B z (fun _ _ => ha _) (fun _ _ => hb _))⟩

theorem solve_work (T U : Input F G → ℕ) (ha : ∀ z x, A.cost z.a x ≤ T z)
    (hb : ∀ z x, B.cost z.d x ≤ U z) :
    UniformComputableInO (encoding A B) vectorEnc (solve A B)
      (fun z => z.k*(T z + U z + z.n + 1) + 1) id (fun z w => width A B z ≤ w) := by
  refine ⟨_,uniform A B,33,0,by decide,?_⟩
  intro z w _ _ _ _
  apply (envelope A B z (fun _ _ => ha z _) (fun _ _ => hb z _)).trans
  have h : T z + U z + 21*z.n + 33 ≤ 33*(T z + U z + z.n + 1) := by omega
  apply (Nat.add_le_add_right (Nat.mul_le_mul_left z.k h) 23).trans
  rw [Nat.mul_left_comm z.k 33]
  simp only [id]
  omega

alias solve_call := call
alias solve_run := run
alias solve_uniform := uniform

/-- Mathematical result and through-halt budget for unit-rate correction. -/
theorem correction {T U : ℕ} (fit : Fits A B z w) (rate : z.rate = 1)
    (left : ∀ v, A.cost z.a v ≤ T) (right : ∀ v, B.cost z.d v ≤ U) :
    solve A B z = List.ofFn ((fun v => v + B.action z.d (z.b - A.action z.a v))^[z.k] z.x) ∧
    ReturnsWithin A B z w (z.k*(T+U+21*z.n+33)+23) := by
  refine ⟨?_,solve_time A B z fit left right⟩
  simp only [solve,iterate,richardson,rate,one_smul]

/-- A diagonal preconditioner costs at most `10*n+4` per call. -/
theorem diagonal_time (z : Input F Diag) (fit : Fits A diagonal.plan z w)
    {T : ℕ} (price : ∀ v, A.cost z.a v ≤ T) :
    ReturnsWithin A diagonal.plan z w (z.k*(T+31*z.n+37)+23) := by
  rw [show T+31*z.n+37 = T+(10*z.n+4)+21*z.n+33 by omega]
  exact solve_time A diagonal.plan z fit price (fun _ => le_rfl)

end
end MatrixAlgorithms.Solver
