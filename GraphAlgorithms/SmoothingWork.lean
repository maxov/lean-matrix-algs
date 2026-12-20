import GraphAlgorithms.SmoothingStep

/-! Run the counted loop, return the length-prefixed iterate, and
connect actual execution to convergence for the unique minimizer. -/
namespace GraphAlgorithms.Smoothing
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

def program : Block :=
  .seq init <| .seq (.loop (belowLength 17 16) body) (.op (.store 21 14))

variable (z : Input) {w : ℕ} {s : D}

def result := List.ofFn (iterate z.G z.x (bound z.G) z.k)
def time := 15*z.n+22*z.m+48 + z.k*(19*z.n+38*z.m+30)
def size := (z.k+1)*(z.n+z.m+1)

theorem program_spec (zero : s.regs 0 = .inl 0) (stored : OutputsSlice s.mem 0 (enc.encode z))
    (room : image z+z.n < 2^w) (fits : z.k < 2^w) :
    ∃ t, ExecWithin w program s t (time z) ∧ slice 21 vectorEnc w (result z) t ∧
      t.regs 15 = .inr (bound z.G)⁻¹ ∧ Outside s t (out z) (1+2*z.n) := by
  obtain ⟨d,setupRun,start⟩ := init_spec z zero stored room fits
  obtain ⟨e,run,h⟩ := scan (body := body) (b := 19*z.n+38*z.m+28) 17 16 fits
    (Inv z s w) (fun _ _ a => ⟨a.idx,a.count⟩) start (fun _ _ a hi => body_spec z a hi)
  have off := offsets z
  have wr := Exec.store (k := w) (x := e) (addr := 21) (src := 14) (a := out z)
    (by change address w (e.regs 21) = _; simp [address,h.ret,show out z < 2^w by omega])
    (by change admissible w (e.regs 14) = true; rw [h.rows]; exact decide_eq_true (by omega))
  rw [h.rows] at wr
  refine ⟨_,(setupRun.seq (run.seq wr.within)).mono (by unfold time; exact le_of_eq (by ring)),
    vector_result (s := e.write (out z) (.inl z.n)) (x := iterate z.G z.x (bound z.G) z.k)
      h.ret (by omega) (by simp [Data.write]) ?_,h.rate,?_⟩
  · intro j
    exact (Function.update_of_ne (by omega : out z+1+j.val ≠ out z) _ _).trans (h.current j)
  · intro j hj
    exact (Function.update_of_ne (by omega : j ≠ out z) _ _).trans (h.rest _ (by omega))

theorem pc : program.size < 2^8 := by decide

theorem space (hw : Cslib.WordRAM.logWidth 8 (size z) ≤ w) :
    program.size < 2^w ∧ image z+z.n < 2^w := by
  obtain ⟨wide,room⟩ := space_of_width hw
  have lower : z.n+z.m+1 ≤ size z := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨pc.trans_le (Nat.pow_le_pow_right (by decide) wide),?_⟩
  unfold image dest out COO.width COO.height COO.weights COO.columns
  omega

theorem program_run (hw : Cslib.WordRAM.logWidth 8 (size z) ≤ w)
    (fit : InputFits w (enc.encode z)) :
    ∃ t, ExecutesSlice (M := real) w (program.program 21)
      (.initList (.inl 0) (enc.encode z)) (vectorEnc.encode (result z)) t ∧ t ≤ time z+1 := by
  obtain ⟨labels,room⟩ := space z hw
  have count : z.k < 2^w := of_decide_eq_true (fit.2 (.inl z.k) (by rw [layout]; simp))
  obtain ⟨_,⟨n,le,run⟩,answer,_⟩ := program_spec z (s := initial _) rfl (initial_slice _) room count
  exact ⟨_,answer.halt run labels,by omega⟩

/-- No solution vector, spectral estimate or degree information is supplied. -/
theorem program_error (hw : Cslib.WordRAM.logWidth 8 (size z) ≤ w)
    (fit : InputFits w (enc.encode z)) :
    ∃ (y : Vec z.n) (t : ℕ), ExecutesSlice (M := real) w (program.program 21)
        (.initList (.inl 0) (enc.encode z)) (vectorEnc.encode (List.ofFn y)) t ∧ t ≤ time z+1 ∧
      ∀ f, (∀ v, objective z.G z.x f ≤ objective z.G z.x v) →
        length₂ (y - f) ≤ (1 - (bound z.G)⁻¹)^z.k * length₂ f := by
  obtain ⟨_,run,cost⟩ := program_run z hw fit
  refine ⟨iterate z.G z.x (bound z.G) z.k,_,run,cost,fun f hf => ?_⟩
  rw [Electrical.unique z.G ((minimizer_iff z.G z.x f).mp hf)]
  exact geometric z.G le_rfl z.x z.k

theorem linear : UniformComputableInOLogWord enc vectorEnc result size id := by
  apply UniformComputableInOLogWord.of_program (k := 8) (c := 49)
    (program.program 21) (by decide) (by decide)
  intro z w hw fit
  obtain ⟨t,run,le⟩ := program_run z hw fit
  refine ⟨t,run,le.trans ?_⟩
  have h : 19*z.n+38*z.m+30 ≤ 49*(z.n+z.m+1) := by omega
  have step := Nat.mul_le_mul_left z.k h
  change time z+1 ≤ 49*size z
  unfold time size
  rw [Nat.add_mul,one_mul,Nat.mul_add 49,Nat.mul_left_comm 49 z.k]
  omega

end
end GraphAlgorithms.Smoothing
