import Applications.Cut.Uniform.Score.Mark

/-! Score an unordered vertex list on Frontier. The first three
scratch cells can be reused once marking has finished. -/
namespace UniformCut.RAM
open GraphAlgorithms MatrixAlgorithms MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

def scoreList : Block := .seq Listed.mark Cut.scoreAt

variable (z : Listed) {w : ℕ} {s : D}

def listTime := 17*z.m+10*z.n+17*z.side.val.length+53

theorem scoreList_spec (wide : 6 ≤ w) (zero : s.regs 0 = .inl 0)
    (stored : OutputsSlice s.mem 0 (Listed.enc.encode z))
    (room : z.scratch + max 3 z.side.val.length ≤ 2^w) :
    ∃ t, ExecWithin w scoreList s t (listTime z) ∧
      OutputsSlice t.mem 0 z.target.cells ∧ slice 11 quantitiesEnc w (quantities z.G z.side) t ∧
      Outside s t z.base (z.n+max 3 z.side.val.length) := by
  obtain ⟨d,run,data,ptr,fr⟩ := z.mark_spec (w := w) zero stored (by omega) (by omega)
  obtain ⟨t,call,keep,answer,rest⟩ := evaluate_spec z.G z.side wide data ptr
    z.target_length.le (by omega)
  have endPtr : z.scratch = z.base+z.n := rfl
  exact ⟨_,(run.seq call).mono (by unfold listTime; omega),keep,answer,
    fun i hi => (rest i (by omega)).trans (fr i (by omega))⟩

def listEntry : Rep real 24 Listed := fun w z s =>
  entry Listed.enc w z s ∧ z.scratch+max 3 z.side.val.length ≤ 2^w

theorem scoreList_time :
    Realizes scoreList listEntry (slice 11 quantitiesEnc) (fun a => quantities a.G a.side)
      listTime (fun s t => ∃ z : Listed, OutputsSlice s.mem 0 (Listed.enc.encode z) ∧
        OutputsSlice t.mem 0 z.target.cells ∧ Outside s t z.base (z.n+max 3 z.side.val.length)) := by
  rintro w a _ ⟨⟨wide,_,rfl⟩,room⟩
  obtain ⟨t,run,data,answer,rest⟩ := scoreList_spec a ((by decide : 6 ≤ 8).trans wide) rfl (initial_slice _) room
  exact ⟨t,run,answer,a,initial_slice _,data,rest⟩

/-- Includes copying the indices, creating the indicator, scoring and halt. -/
theorem scoreList_work : UniformComputableInOLogWord Listed.enc quantitiesEnc
    (fun z => quantities z.G z.side) (fun z => z.n+z.m) (· + 1) := by
  apply scoreList_time.work (k := 8) (c := 54) (by decide) (by decide) (by decide)
  · intro a w hw fit
    obtain ⟨wide,space⟩ := space_of_width hw
    exact ⟨⟨wide,fit,rfl⟩,by have := a.small; unfold Listed.scratch Listed.base; omega⟩
  · intro a
    have := a.small
    unfold listTime
    omega

end
end UniformCut.RAM
