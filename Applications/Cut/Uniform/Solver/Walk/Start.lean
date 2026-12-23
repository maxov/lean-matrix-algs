import Applications.Cut.Uniform.Solver.Walk.Step

/-! Prepare the all-ones shift and the centered Gaussian vector,
preserving the complete table for the sketch branch. -/
noncomputable section
namespace UniformCut.RAM.Walk
open MatrixAlgorithms Kernel RAMLib RAMLib.Algebraic RAMLib.Registers RAMLib.Online.Flat
variable {n m k p w v q d g : ℕ} {s : Data 25} {x : Vec n}

def start (g d n : ℕ) : CPU 25 :=
  .seq (rename regs (fillAt n d 1))
    (.seq (rename (Solve.seven RateLoop.sampler) (copyAt g (d+n) n)) (center n (d+n)))

theorem start_spec (one : 1 < 2^v) (fit : d+n+n < 2^v)
    (safe : g+n ≤ d) (vec : Holds (view regs s) g x) :
    ∃ t, Cslib.GenericRAM.ExecWithin v (start g d n) s t (25*n+32) ∧
      Holds (view regs t) d (1 : Vec n) ∧ Holds (view regs t) (d+n) (WalkCall.center x) ∧
      (∀ i, i < d ∨ d+n+n ≤ i → t.mem i = s.mem i) ∧
      ∀ i, kept i → t.regs i = s.regs i := by
  obtain ⟨a,init,ones,rest⟩ := fillAt_spec (view regs s) one (by omega : d+n < 2^v) 1
  rw [Rat.cast_one] at ones
  let u := merge regs s a
  let locals := Solve.seven RateLoop.sampler
  obtain ⟨b,move,out,fr⟩ := copyAt_spec (s := view locals u) (z := fun i => .inr (x i))
    (q := g) one fit (by omega) (.inl (by omega))
    (fun i => (rest (g+i.val) (.inl (by omega))).trans (vec i)) (fun _ => rfl)
  let z := merge locals u b
  obtain ⟨t,run,val,same,keep⟩ := center_spec (s := z) (b := x) out one fit
  have first := (Registers.exec regs (x := s) init).within
  have copy := (Registers.exec locals (x := u) move).within
  refine ⟨t,(first.seq (copy.seq run)).mono (by omega),?_,val,?_,?_⟩
  · intro i
    exact (same (d+i.val) (by omega)).trans ((fr _ (by omega)).trans (ones i))
  · exact fun j hj => (same j (by omega)).trans ((fr j (by omega)).trans (rest j (by omega)))
  intro i hi
  apply (keep i hi).trans
  exact (Frame.saved copy i (by rcases hi with (rfl|rfl|rfl|rfl|rfl)|rfl|rfl <;> rfl)).trans
    (Frame.saved first i (by rcases hi with (rfl|rfl|rfl|rfl|rfl)|rfl|rfl <;> rfl))

theorem gaussian {z : Observed.Draw (Fin n)}
    (stored : Cslib.GenericRAM.OutputsSlice s.mem g (Grid.Coordinates.Decoder.output p z)) :
    Holds (view regs s) g z.1 := by
  intro i
  have h := stored i.val (by simp [Grid.Coordinates.Decoder.output]; omega)
  unfold Grid.Coordinates.Decoder.output at h
  rw [List.getElem_append_left (by simp),List.getElem_ofFn] at h
  exact h

end UniformCut.RAM.Walk
