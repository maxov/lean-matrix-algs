import Algorithms.Solvers.Chebyshev.Loop
import Algorithms.Solvers.Chebyshev.Theory

/-! Uniform execution through halt. The mathematical convergence
conditions are independent of the RAM execution and its instruction count. -/
noncomputable section
namespace MatrixAlgorithms.Chebyshev.RAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Operator

variable {F G : Shape} (A : Family F) (B : Family G) (z : Input F G) {w : ℕ}

def test : Cond real 29 := belowLength 17 16
def program : Program := .seq setup (.loop test (body A B))

private theorem test_eval {i : ℕ} {s : Machine} (hi : i ≤ z.k) (h : LiveState A B z i w s) :
    test.eval w s = some (decide (i < z.k)) :=
  belowLength_eval h.fixed.fits hi h.fixed.idx h.fixed.count

def budget := charge A B z z.k (4*z.n+34) 42
def answer := List.ofFn (iterate A B z z.k)
def peak (n T : ℕ) := storage n (4*n+34) 42 T

theorem envelope {T : ℕ} (bound : ∀ i < z.k, cost A B z i ≤ T) :
    budget A B z ≤ 4*z.n+37+z.k*(T+32*z.n+44) :=
  charge_le (setup := 4*z.n+34) (overhead := 42) A B z bound

attribute [local irreducible] enc

/-- Any width covering the last program label, the three scratch vectors
and the iteration count suffices for the encoded request. -/
theorem solve_run (pc : (program A B).size < 2^w) (room : limit A B z < 2^w)
    (count : z.k < 2^w) :
    (∃ j, ExecutesSlice (M := real) w ((program A B).program 0)
        (.initList (.inl 0) ((enc A B).encode z)) (vectorEnc.encode (answer A B z)) j ∧
        j ≤ budget A B z) ∧
    ∀ T, (∀ i < z.k, cost A B z i ≤ T) → ∀ fuel,
      Clock.Space w ((program A B).program 0) fuel (.initList (.inl 0) ((enc A B).encode z))
        (peak z.n T) := by
  let startState := State.initList (M := real) (r := 29) (.inl 0) ((enc A B).encode z)
  obtain ⟨a,ex,start,_⟩ := setup_spec A B z (s := startState.data) rfl
    (State.outputsSlice_initList (M := real) (r := 29) (.inl 0) ((enc A B).encode z) rfl) room count
  have result := run_checked A B z (k := z.k) (setup := 4*z.n+34) (overhead := 42)
    ((enc A B).encode z) setup (body A B) test (LiveState A B z)
    pc ⟨a,ex,start⟩ (fun _ _ _ => test_eval A B z)
    (fun _ _ _ => body_spec A B z)
    (fun t last => ⟨last.fixed.zero,
      vectorResult (x := iterate A B z z.k) (s := t) (ret := 0) (p := 0)
        last.fixed.zero (by unfold limit at room; omega) last.fixed.len last.vector⟩)
  exact result

def width := Cslib.WordRAM.logWidth 8 (extent A B z + (program A B).size)

theorem space (hw : width A B z ≤ w) :
    (program A B).size < 2^w ∧ limit A B z < 2^w := by
  have h := (space_of_width hw).2
  have off := (offsets A.toStorage B.toStorage z).1
  unfold limit
  constructor <;> omega

theorem count_fits (fit : InputFits w ((enc A B).encode z)) : z.k < 2^w := by
  apply of_decide_eq_true (fit.2 (.inl z.k) ?_)
  rw [layout,Preconditioned.layout]
  simp [Input.problem]

theorem solve_uniform :
    UniformComputableInTime (enc A B) vectorEnc (answer A B) (fun z _ => budget A B z)
      (fun z w => width A B z ≤ w) := by
  refine ⟨29,(program A B).program 0,fun z _ =>
    ⟨InputFits.exists_ge _ _,answer A B z,rfl,fun w hw fit => ?_⟩⟩
  obtain ⟨pc,room⟩ := space A B z hw
  exact (solve_run A B z pc room (count_fits A B z fit)).1

/-- Runtime iteration count, with an energy-norm estimate for every
solution. A caller supplies the spectral endpoints and count. -/
theorem solve_approx (hw : width A B z ≤ w) (count : z.k < 2^w)
    (h : Spectrum (A.action z.a) (B.action z.d) z.lower z.upper)
    {ε : ℝ} (pos : 0 < ε) (enough : steps z.lower z.upper ε ≤ z.k) :
    ∃ (v : Vec z.n) (j : ℕ), ExecutesSlice (M := real) w ((program A B).program 0)
      (.initList (.inl 0) ((enc A B).encode z)) (vectorEnc.encode (List.ofFn v)) j ∧
      j ≤ budget A B z ∧ ∀ y, A.action z.a y = z.b →
        Real.sqrt (energy (A.action z.a) (v-y)) ≤
          ε * Real.sqrt (energy (A.action z.a) (z.x-y)) := by
  obtain ⟨pc,room⟩ := space A B z hw
  obtain ⟨j,run,time⟩ := (solve_run A B z pc room count).1
  exact ⟨iterate A B z z.k,j,run,time,fun _ sol => h.accuracy _ sol pos enough⟩

end MatrixAlgorithms.Chebyshev.RAM
