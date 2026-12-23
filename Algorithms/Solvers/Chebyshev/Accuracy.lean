import Algorithms.Solvers.Chebyshev.Loop
import Algorithms.Solvers.Chebyshev.Tolerance

/-!
# An accuracy-driven Chebyshev solver

A single program for each pair of stored operator families returns the
first iterate certified by the exact Chebyshev bound. Width and peak
storage do not depend on the iteration count, even for very small ε.
-/
noncomputable section
namespace MatrixAlgorithms.Chebyshev.RAM.Problem
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Operator

variable {F G : Shape} (A : Family F) (B : Family G) (z : Problem F G) {w : ℕ}

def program : Code := .seq setup (.loop test (body A B))
def budget := charge A B z.raw z.count (4*z.n+40) 43
def answer := List.ofFn (iterate A B z.raw z.count)
def peak (n T : ℕ) := storage n (4*n+40) 43 T

/-- Every pass costs both operator queries, 32n vector instructions
and 45 other instructions. Initialization, final test and halt cost 4n+43. -/
theorem envelope {T : ℕ} (bound : ∀ i < z.count, cost A B z.raw i ≤ T) :
    budget A B z ≤ 4*z.n+43 + steps z.lower z.upper z.ε * (T+32*z.n+45) :=
  (charge_le A B z.raw bound).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (stopIndex_le z.positive z.ordered z.tolerance)) _)

theorem solve_run (pc : (program A B).size < 2^w) (room : limit A B z.raw < 2^w) :
    (∃ j, ExecutesSlice (M := real) w ((program A B).program 0)
        (.initList (.inl 0) ((encoding A B).encode z)) (vectorEnc.encode (answer A B z)) j ∧
        j ≤ budget A B z) ∧
    ∀ T, (∀ i < z.count, cost A B z.raw i ≤ T) → ∀ fuel,
      Clock.Space w ((program A B).program 0) fuel
        (.initList (.inl 0) ((encoding A B).encode z)) (peak z.n T) := by
  refine run_checked A B z.raw (k := z.count) (setup := 4*z.n+40) (overhead := 43)
    ((encoding A B).encode z) setup (body A B) test (Active A B z) pc ?_
    (fun _ _ _ => test_eval A B z) (fun _ _ _ _ => body_spec A B z) ?_
  · exact setup_spec A B z rfl
      (State.outputsSlice_initList (M := real) (r := 33) (.inl 0) _ rfl) room
  intro t last
  exact ⟨last.state.fixed.zero,vectorResult (x := iterate A B z.raw z.count) (s := t) (ret := 0)
    (p := 0) last.state.fixed.zero (by unfold limit at room; omega)
    last.state.fixed.len last.state.vector⟩

def width := Cslib.WordRAM.logWidth 8 (extent A B z.raw + (program A B).size)

theorem space (hw : width A B z ≤ w) :
    (program A B).size < 2^w ∧ limit A B z.raw < 2^w := by
  have h := (space_of_width hw).2
  have off := (offsets A.toStorage B.toStorage z.raw).1
  unfold limit
  constructor <;> omega

theorem solve_uniform :
    UniformComputableInTime (encoding A B) vectorEnc (answer A B) (fun z _ => budget A B z)
      (fun z w => width A B z ≤ w) := by
  refine ⟨33,(program A B).program 0,fun z _ =>
    ⟨InputFits.exists_ge _ _,answer A B z,rfl,fun w hw _ => ?_⟩⟩
  obtain ⟨pc,room⟩ := space A B z hw
  exact (solve_run A B z pc room).1

/-- This is the actual flat execution for the supplied tolerance. The
time estimate uses the worst-case square-root condition-number schedule.
The space estimate covers every prefix, including partial operator calls. -/
theorem solve_approx (hw : width A B z ≤ w)
    (h : Spectrum (A.action z.a) (B.action z.d) z.lower z.upper)
    {T : ℕ} (bound : ∀ i < z.count, cost A B z.raw i ≤ T) :
    ∃ (v : Vec z.n) (j : ℕ), ExecutesSlice (M := real) w ((program A B).program 0)
      (.initList (.inl 0) ((encoding A B).encode z)) (vectorEnc.encode (List.ofFn v)) j ∧
      j ≤ 4*z.n+43 + steps z.lower z.upper z.ε * (T+32*z.n+45) ∧
      (∀ fuel, Clock.Space w ((program A B).program 0) fuel
        (.initList (.inl 0) ((encoding A B).encode z)) (peak z.n T)) ∧
      ∀ y, A.action z.a y = z.b → Real.sqrt (energy (A.action z.a) (v-y)) ≤
        z.ε * Real.sqrt (energy (A.action z.a) (z.x-y)) := by
  obtain ⟨pc,room⟩ := space A B z hw
  obtain ⟨⟨j,run,time⟩,memory⟩ := solve_run A B z pc room
  exact ⟨iterate A B z.raw z.count,j,run,time.trans (envelope A B z bound),memory T bound,
    fun _ sol => h.stopped z.positive z.ordered z.tolerance z.x sol⟩

end MatrixAlgorithms.Chebyshev.RAM.Problem
