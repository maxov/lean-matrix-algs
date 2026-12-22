import Algorithms.Solvers.Richardson.Theory
import Algorithms.Solvers.Richardson.Dense.Step

/-! Uniform Richardson iteration. The iteration count and rate are supplied as input.
No convergence assumption is needed to prove the value of the requested iterate. -/
namespace MatrixAlgorithms.Richardson
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

def body : Block := .seq stepProgram (.op (.alu .wordAdd 17 ![17,1]))
def loop : Block := .loop (belowLength 17 16) body
def program : Block := .seq setup loop

theorem body_spec (a : Input) (i : ℕ) (hi : i < a.k) :
    Realizes body (live a i) (live a (i+1)) (step a) (fun _ => stepCost a.n + 1) (Changes a) := by
  intro w x s hs
  obtain ⟨t, run, ⟨h, data⟩, frame⟩ := step_spec a i w x s hs
  have inc := exec_wordAdd (dst := 17) h.idx h.one (Nat.lt_of_le_of_lt hi h.fits : i+1 < 2^w)
  refine ⟨_, run.seq inc.within, ⟨?_, ?_⟩, ⟨by simp, frame.mem⟩⟩
  · exact ⟨⟨⟨h.one, h.len⟩, h.zero, h.scratch, h.eta, h.rows, h.bptr,
      h.count, rfl, h.matrix⟩, h.lenCell, h.mat, h.b, h.room, h.fits⟩
  · exact data

theorem loop_spec (a : Input) :
    Realizes loop (live a 0) (live a a.k) ((step a)^[a.k])
      (fun _ => a.k * (stepCost a.n + 1 + 2) + 2) (Changes a) :=
  Realizes.iterate 17 16 (live a) (fun _ _ _ _ h => ⟨h.1.fits, h.1.idx, h.1.count⟩)
    (body_spec a) Frame.refl (fun _ _ _ h g => h.trans g)

def solve (a : Input) := List.ofFn (richardson a.A.mulVec id a.b a.x a.rate a.k)
def budget (a : Input) := 22 + a.k * (9*a.n^2 + 39*a.n + 21)

theorem solve_time : Realizes program (withSpace enc) (slice 0 vectorEnc) solve
    (fun a => 19 + (a.k * (stepCost a.n + 1 + 2) + 2))
    (fun s t => ∃ a : Input, s = initial (enc.encode a) ∧ Changes a s t) := by
  intro w a s hs
  obtain ⟨d, prep, hd, mem⟩ := setup_spec hs
  obtain ⟨t, run, ⟨ht, data⟩, frame⟩ := loop_spec a w _ d hd
  have fit := ht.room
  refine ⟨t, prep.within.seq run, vector_result ht.zero (by omega) ht.lenCell data,
    a, hs.1.2.2, ⟨by simp, ?_⟩⟩
  exact fun j hj => (frame.mem j hj).trans (congrFun mem j)

/-- The threshold depends only on dimension. The iteration counter must also fit by
the ordinary input-fit condition, even for iteration schedules larger than a polynomial. -/
theorem room {w : ℕ} (a : Input) (hw : Cslib.WordRAM.logWidth 8 a.n ≤ w) :
    2 * (enc.encode a).length + 2 < 2^w := by
  rw [length]
  unfold tmp rhs Dense.size dense
  dsimp
  unfold Cslib.WordRAM.logWidth at hw
  have hn : a.n+1 ≤ 2^(Nat.log 2 a.n + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  calc
    _ < 16 * (a.n+1)^2 := by nlinarith
    _ ≤ 16 * (2^(Nat.log 2 a.n+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)
    _ = 2^(4 + (Nat.log 2 a.n+1)*2) := by rw [pow_add 2 4, pow_mul]; rfl
    _ ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)

theorem solve_run (a : Input) {w : ℕ} (hw : Cslib.WordRAM.logWidth 8 a.n ≤ w)
    (fit : InputFits w (enc.encode a)) :
    ∃ n, ExecutesSlice (M := real) w (program.program 0)
      (.initList (.inl 0) (enc.encode a)) (vectorEnc.encode (solve a)) n ∧ n ≤ budget a := by
  have wide := (space_of_width hw).1
  have pc : program.size < 2^w :=
    lt_of_lt_of_le (by decide : program.size < 2^8) (Nat.pow_le_pow_right (by decide) wide)
  obtain ⟨n, run, bound⟩ := solve_time.executesSlice (w := w) (a := a) (s := initial (enc.encode a))
    ⟨⟨wide, fit, rfl⟩, room a hw⟩ pc
  exact ⟨n, run, bound.trans (le_of_eq (by unfold stepCost budget; ring))⟩

/-- With zero iterations even an arbitrary nonzero initial iterate must be returned intact. -/
theorem zero_steps (a : Input) (hk : a.k = 0) {w : ℕ}
    (hw : Cslib.WordRAM.logWidth 8 a.n ≤ w) (fit : InputFits w (enc.encode a)) :
    ∃ n, ExecutesSlice (M := real) w (program.program 0) (.initList (.inl 0) (enc.encode a))
      (vectorEnc.encode (List.ofFn a.x)) n ∧ n ≤ 22 := by
  simpa only [solve, richardson, budget, hk, Function.iterate_zero_apply, Nat.zero_mul, Nat.add_zero]
    using solve_run a hw fit

/-- The actual output of the assembled program satisfies the contraction estimate
when the supplied matrix and rate meet its hypotheses. -/
theorem solve_approx (a : Input) {w : ℕ} (hw : Cslib.WordRAM.logWidth 8 a.n ≤ w)
    (fit : InputFits w (enc.encode a)) (z : Vec a.n) (ρ : ℝ) (sol : a.A.mulVec z = a.b)
    (h : Contract a.A.mulVecLin LinearMap.id a.rate ρ) :
    ∃ (y : Vec a.n) (n : ℕ), ExecutesSlice (M := real) w (program.program 0)
      (.initList (.inl 0) (enc.encode a)) (vectorEnc.encode (List.ofFn y)) n ∧
      n ≤ budget a ∧ l2 (y - z) ≤ ρ^a.k * l2 (a.x - z) := by
  obtain ⟨n, run, cost⟩ := solve_run a hw fit
  exact ⟨richardson a.A.mulVec id a.b a.x a.rate a.k, n, run, cost,
    convergence a.A.mulVecLin LinearMap.id a.b a.x z a.rate ρ sol h a.k⟩

/-- One uniform program accepts every supplied iteration count. -/
theorem solve_uniform : UniformComputableInTime enc vectorEnc solve (fun a _ => budget a)
    (fun a w => Cslib.WordRAM.logWidth 8 a.n ≤ w) :=
  ⟨24, program.program 0, fun a _ =>
    ⟨InputFits.exists_ge _ _, solve a, rfl, fun _ hw => solve_run a hw⟩⟩

/-- Fix a schedule for an asymptotic statement with dimension as its single size parameter.
The count is still read from the input. -/
abbrev Scheduled (k : ℕ → ℕ) := {a : Input // a.k = k a.n}

instance (k : ℕ → ℕ) : RealEncodable (Scheduled k) :=
  ⟨enc.comap Subtype.val Subtype.val_injective⟩

theorem solve_work (k : ℕ → ℕ) : RealComputableInO (fun a : Scheduled k => solve a.val)
    (fun n => 1 + k n * (n+1)^2) (fun a => a.val.n) := by
  apply UniformComputableInOLogWord.of_program (k := 8) (c := 22)
    (program.program 0) (by decide) (by decide)
  intro a w hw fit
  obtain ⟨n, run, bound⟩ := solve_run a.val hw fit
  refine ⟨n, run, bound.trans ?_⟩
  unfold budget
  rw [a.property]
  have h : 9*a.val.n^2 + 39*a.val.n + 21 ≤ 22*(a.val.n+1)^2 := by nlinarith
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left (k a.val.n) h) 22).trans
    (le_of_eq (by ring))

end
end MatrixAlgorithms.Richardson
