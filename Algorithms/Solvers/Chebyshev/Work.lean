import Algorithms.Solvers.Chebyshev.Loop
import Algorithms.Solvers.Chebyshev.Theory

/-! Uniform execution through halt. The mathematical convergence
conditions are independent of the RAM execution and its instruction count. -/
noncomputable section
namespace MatrixAlgorithms.Chebyshev.RAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Operator

variable {F G : Shape} (A : Family F) (B : Family G) (z : Input F G) {w : ℕ}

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
  let s := State.initList (M := real) (r := 29) (.inl 0) ((enc A B).encode z)
  obtain ⟨a,ex,start,_⟩ := setup_spec A B z (s := s.data) rfl
    (State.outputsSlice_initList (M := real) (r := 29) (.inl 0) _ rfl) room count
  obtain ⟨t,⟨n,le,run⟩,last,_⟩ := loop_spec A B z start
  have zero : t.regs 0 = .inl 0 := last.fixed.zero
  have out : slice 0 vectorEnc w (answer A B z) t :=
    vectorResult (x := iterate A B z z.k) zero
      (by unfold limit at room; omega) last.fixed.len last.vector
  have full : Exec w (program A B) s.data t (4*z.n+34+n) := ex.seq run
  refine ⟨⟨_,out.halt full pc,by unfold budget; omega⟩,?_⟩
  intro T bound
  have mem := Clock.Local.seq ex (loop_peak A B z start bound run)
  exact mem.finish full 0 (fun j hj => decide_eq_true (hj.trans_lt pc))
    (by rw [zero]; exact decide_eq_true (Nat.two_pow_pos w))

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
