import Algorithms.Solvers.ConjugateGradient.Step
import Algorithms.Solvers.ConjugateGradient.Theory
import Algorithms.Solvers.VectorLoop

/-!
# Uniform conjugate gradient

The caller sets the iteration count. No spectral data or solution is used
during execution. The completed vector replaces the initial guess.
-/
noncomputable section
namespace MatrixAlgorithms.ConjugateGradient.RAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Operator

variable {F G : Shape} (A : Family F) (B : Family G) (z : Input F G) {w : ℕ}

def test : Cond real 24 := belowLength 17 16
def program : Block := .seq (setup A) (.loop test (body A B))

def answer := List.ofFn (current A B z z.k).x
def price (i : ℕ) := cost A B z i + 51*z.n+53
def budget := VectorLoop.total (price A B z) z.k (startCost A z)
def peak (T : ℕ) := VectorLoop.peak z.n (startCost A z) (T+51*z.n+53)

theorem envelope {T : ℕ} (bound : ∀ i < z.k, cost A B z i ≤ T) :
    budget A B z ≤ A.cost z.a z.x + 17*z.n+40 + z.k*(T+51*z.n+55) := by
  exact VectorLoop.total_le (price A B z) z.k (startCost A z) (T := T+51*z.n+53)
    (fun i hi => Nat.add_le_add_right (Nat.add_le_add_right (bound i hi) _) _)

attribute [local irreducible] enc

theorem solve_run (pc : (program A B).size < 2^w) (room : limit A B z < 2^w) (fit : z.k < 2^w) :
    (∃ j, ExecutesSlice (M := real) w ((program A B).program 0)
        (.initList (.inl 0) ((enc A B).encode z)) (vectorEnc.encode (answer A B z)) j ∧
        j ≤ budget A B z) ∧
    ∀ T, (∀ i < z.k, cost A B z i ≤ T) → ∀ fuel,
      Clock.Space w ((program A B).program 0) fuel
        (.initList (.inl 0) ((enc A B).encode z)) (peak A z T) := by
  obtain ⟨_,img,res,_⟩ := offsets A.toStorage B.toStorage z
  have scratch : limit A B z ≤ (buf A B z).image + 3*z.n := by unfold limit; omega
  have result := VectorLoop.run (price A B z) z.k (startCost A z)
    ((enc A.toStorage B.toStorage).encode z) (current A B z z.k).x (buf A.toStorage B.toStorage z).image (limit A.toStorage B.toStorage z) scratch
    (setup A) (body A B) test (invariant A B z) pc
    (setup_spec A B z rfl
      (Cslib.GenericRAM.State.outputsSlice_initList (M := real) (r := 24) (.inl 0) _ rfl)
      room fit)
    (fun _ _ _ hi h => belowLength_eval h.fixed.fits hi h.fixed.idx h.fixed.count)
    (fun _ _ _ => body_spec A B z) (fun t last =>
      ⟨last.fixed.zero,vectorResult (x := (current A B z z.k).x) (s := t) (ret := 0)
        (p := 0) last.fixed.zero (by unfold limit at room; omega) last.fixed.len last.vector⟩)
  exact ⟨result.1,fun T bound => result.2 (T+51*z.n+53) fun i hi =>
    Nat.add_le_add_right (Nat.add_le_add_right (bound i hi) _) _⟩

def width := Cslib.WordRAM.logWidth 8 (((enc A B).encode z).length + (program A B).size)

theorem space (hw : width A B z ≤ w) :
    (program A B).size < 2^w ∧ limit A B z < 2^w := by
  have h := (space_of_width hw).2
  obtain ⟨off,img,res,base⟩ := offsets A.toStorage B.toStorage z
  unfold limit
  constructor <;> omega

attribute [local semireducible] enc

theorem count_fits (fit : InputFits w ((enc A B).encode z)) : z.k < 2^w := by
  apply of_decide_eq_true (fit.2 (.inl z.k) ?_)
  change _ ∈ (Preconditioned.enc A B).encode (z.request 0)
  rw [Preconditioned.layout]
  simp [Input.request]

theorem solve_uniform :
    UniformComputableInTime (enc A B) vectorEnc (answer A B) (fun z _ => budget A B z)
      (fun z w => width A B z ≤ w) := by
  refine ⟨24,(program A B).program 0,fun z _ =>
    ⟨InputFits.exists_ge _ _,answer A B z,rfl,fun w hw fit => ?_⟩⟩
  obtain ⟨pc,room⟩ := space A B z hw
  exact (solve_run A B z pc room (count_fits A B z fit)).1

/-- Joint correctness, time and peak bound. No endpoint or solution is
encoded. The same run gives a relative-error estimate at a sufficient count
and an exact answer once the count reaches the rank of BA. -/
theorem solve_correct (hw : width A B z ≤ w) (fit : z.k < 2^w)
    {m M : ℝ} (h : Chebyshev.Spectrum (A.action z.a) (B.action z.d) m M)
    {T : ℕ} (bound : ∀ i < z.k, cost A B z i ≤ T) :
    ∃ (v : Vec z.n) (j : ℕ), ExecutesSlice (M := real) w ((program A B).program 0)
      (.initList (.inl 0) ((enc A B).encode z)) (vectorEnc.encode (List.ofFn v)) j ∧
      j ≤ A.cost z.a z.x + 17*z.n+40 + z.k*(T+51*z.n+55) ∧
      (∀ fuel, Clock.Space w ((program A B).program 0) fuel
        (.initList (.inl 0) ((enc A B).encode z)) (peak A z T)) ∧
      ∀ y, A.action z.a y = z.b →
        (Module.finrank ℝ (LinearMap.range ((B.action z.d).comp (A.action z.a))) ≤ z.k →
          A.action z.a v = z.b) ∧
        ∀ ε : ℝ, 0 < ε → Chebyshev.steps m M ε ≤ z.k →
          Real.sqrt (Chebyshev.energy (A.action z.a) (v-y)) ≤
            ε * Real.sqrt (Chebyshev.energy (A.action z.a) (z.x-y)) := by
  obtain ⟨pc,room⟩ := space A B z hw
  obtain ⟨⟨j,run,time⟩,mem⟩ := solve_run A B z pc room fit
  exact ⟨(current A B z z.k).x,j,run,time.trans (envelope A B z bound),mem T bound,
    fun _ sol => ⟨exact_of_rank (admissible_of_spectrum h) sol z.x,fun _ pos count => accuracy z.x h sol pos count⟩⟩

end MatrixAlgorithms.ConjugateGradient.RAM
