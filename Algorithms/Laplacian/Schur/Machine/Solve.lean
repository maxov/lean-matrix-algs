import Algorithms.Laplacian.Schur.Machine.StageRequest
import Computation.Algebraic.AddressSpace

/-!
# A tolerance-driven recursive network solve

A single program constructs the preconditioner in a temporary stack and
retains its dense action. Each outer pass reads the original matrix and
the materialized action once. All iteration counts are analysis bounds.
-/
noncomputable section
namespace GraphAlgorithms.Schur.Machine.Request
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open MatrixAlgorithms.Chebyshev (energy)
open MatrixAlgorithms.Chebyshev.RAM (Problem)
variable (u : Request) {w : ℕ}

private theorem passes :
    u.problem.count ≤ ⌈Real.log (2/u.ε)⌉₊ := by
  apply (Chebyshev.stopIndex_le u.problem.positive u.problem.ordered u.pos).trans
  change Chebyshev.steps (Halving.lower u.n) (Halving.upper u.n) u.ε ≤ _
  by_cases few : u.n < 2
  · simp [Chebyshev.steps,Halving.lower,Halving.upper,few]
    have h := Nat.le_ceil (Real.log (2/u.ε))
    have pos : 0 ≤ (⌈Real.log (2/u.ε)⌉₊ : ℝ) := by positivity
    linarith
  have root : Real.sqrt (4:ℝ) = 2 := by rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
  simp only [Chebyshev.steps,Halving.lower,Halving.upper,ite_eq_right few]
  norm_num [root]

private def bootCode : Code real 33 :=
  .seq (Registers.rename (Registers.initial (by decide : 24 ≤ 33)) prepare) Problem.setup

def solver : Code real 33 :=
  .seq bootCode (.loop Problem.test (Problem.body contiguous contiguous))

def value : Vec u.n := Chebyshev.RAM.iterate contiguous contiguous u.problem.raw u.problem.count

theorem accurate (y : Vec u.n) (solution : u.A.mulVecLin y = u.b) :
    Real.sqrt (energy u.A.mulVecLin (u.value-y)) ≤
      u.ε * Real.sqrt (energy u.A.mulVecLin (u.x-y)) :=
  (Halving.dense_spectrum u.A u.net).stopped
    u.problem.positive u.problem.ordered u.pos u.x solution

def budget (n : ℕ) (ε : ℝ) :=
  prepTime n + (4*n+43 + ⌈Real.log (2/ε)⌉₊*(28*n^2+40*n+67))

def capacityBound (n : ℕ) := reserve n + solver.size

def width (n : ℕ) := (capacityBound n).log2 + 1

private theorem run (hw : width u.n ≤ w) :
    ∃ j, ExecutesSlice (M := real) w (solver.program 0) (.initList (.inl 0) (enc.encode u))
      (vectorEnc.encode (List.ofFn u.value)) j ∧ j ≤ budget u.n u.ε := by
  have size : capacityBound u.n < 2^w := Nat.lt_log2_self.trans_le
    (Nat.pow_le_pow_right (by decide) hw)
  unfold capacityBound at size
  have pc : solver.size < 2^w := by omega
  have room : reserve u.n < 2^w := by omega
  let x := (State.initList (M := real) (r := 33) (.inl 0) (enc.encode u)).data
  have start := State.outputsSlice_initList (M := real) (r := 33) (.inl 0) (enc.encode u) rfl
  obtain ⟨t,prep,zero,data⟩ := prepare_spec u
    (s := Registers.view (Registers.initial (by decide : 24 ≤ 33)) x) rfl start room
  obtain ⟨y,⟨k,hk,go⟩,eq,_⟩ := Registers.invokeWithin (x := x) (by decide : 24 ≤ 33) prep
  subst t
  let z := u.problem
  have enough := u.limit.trans_lt room
  obtain ⟨v,boot,active⟩ := Problem.setup_spec contiguous contiguous z (s := y) zero data enough
  have last (p : Problem.Bank) (h : Problem.Active contiguous contiguous z z.count w p) :
      p.regs 0 = .inl 0 ∧ slice 0 vectorEnc w (List.ofFn u.value) p := by
    refine ⟨h.state.fixed.zero,vectorResult (x := u.value) (s := p) (ret := 0)
      (p := 0) h.state.fixed.zero ?_ h.state.fixed.len h.state.vector⟩
    have h := (capacity u.n).2.2.2.2.2
    have := Nat.le_mul_self u.n
    omega
  obtain ⟨⟨j,exec,price⟩,_⟩ := Chebyshev.RAM.run_checked contiguous contiguous z.raw
    (k := z.count) (setup := k+(4*z.n+40)) (overhead := 43) (enc.encode u) bootCode
    (Problem.body contiguous contiguous) Problem.test (Problem.Active contiguous contiguous z)
    pc ⟨v,go.seq boot,active⟩ (fun _ _ _ => Problem.test_eval contiguous contiguous z)
    (fun _ _ _ _ => Problem.body_spec contiguous contiguous z) last
  refine ⟨j,exec,price.trans ?_⟩
  let c := 4*u.n+u.n*u.n*14+11
  have both : ∀ i < z.count, Chebyshev.RAM.cost contiguous contiguous z.raw i ≤ c+c :=
    fun _ _ => le_rfl
  apply (Chebyshev.RAM.charge_le contiguous contiguous z.raw both).trans
  have pass : c+c+32*z.raw.n+43+2 = 28*u.n^2+40*u.n+67 := by
    change c+c+32*u.n+43+2 = _
    unfold c
    ring
  rw [pass]
  have loop := Nat.mul_le_mul_right (28*u.n^2+40*u.n+67) u.passes
  change k+(4*u.n+40)+3+u.problem.count*_ ≤ _
  unfold budget
  omega

/-- The output accuracy holds for every consistent right-hand side,
including on singular inputs. All inputs, even inconsistent ones, have
the stated run, instruction count and peak changed-cell bound. -/
theorem solve (hw : width u.n ≤ w) :
    InputFits w (enc.encode u) ∧
    (∃ j, ExecutesSlice (M := real) w (solver.program 0) (.initList (.inl 0) (enc.encode u))
      (vectorEnc.encode (List.ofFn u.value)) j ∧ j ≤ budget u.n u.ε) ∧
    (∀ fuel, Clock.Space w (solver.program 0) fuel
      (.initList (.inl 0) (enc.encode u)) (2*capacityBound u.n)) ∧
    ∀ y, u.A.mulVecLin y = u.b → Real.sqrt (energy u.A.mulVecLin (u.value-y)) ≤
      u.ε * Real.sqrt (energy u.A.mulVecLin (u.x-y)) := by
  have room : reserve u.n < 2^w := (Nat.le_add_right _ solver.size).trans_lt
    (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) hw))
  refine ⟨u.fits room,run u hw,?_,u.accurate⟩
  obtain ⟨j,small,_⟩ := run u (w := width u.n) le_rfl
  have pos : 0 < capacityBound u.n := by
    have fit := (capacity u.n).2.2.2.2.2
    unfold capacityBound
    omega
  exact peak_of_log pos hw small

theorem uniform :
    UniformComputableInTime enc vectorEnc (fun u => List.ofFn u.value)
      (fun u _ => budget u.n u.ε) (fun u w => width u.n ≤ w) := by
  refine ⟨33,solver.program 0,fun u _ =>
    ⟨InputFits.exists_ge _ _,List.ofFn u.value,rfl,fun _ hw _ => run u hw⟩⟩

end GraphAlgorithms.Schur.Machine.Request
