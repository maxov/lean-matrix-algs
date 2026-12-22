import Algorithms.Matrix.Vector.Input

/-!
# Zero-step lower bounds for vector operations

These results concern every block with the indicated input and output
conventions. They do not depend on our choice of implementation.
-/
namespace MatrixAlgorithms.Vector
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

-- With zero steps every register still points to the start of the input.
private theorem initial_output {α : Type} {p : Block} {ret : Reg} {F : D → D → Prop}
    {enc : ValueEncoding real α} {f : PairInput → α}
    (h : RAMLib.Realizes p (entry pairEnc) (RAMLib.Algebraic.slice ret enc) f (fun _ => 0) F)
    (a : PairInput) :
    OutputsSlice (initial (pairEnc.encode a)).mem 0 (enc.encode (f a)) := by
  obtain ⟨w,wide,fit⟩ := InputFits.exists_ge (pairEnc.encode a) 8
  obtain ⟨t,run,⟨ptr,hr,_,_,out,_⟩,_⟩ := h w a _ ⟨wide,fit,rfl⟩
  have eq := RAMLib.zero_cost run
  subst t
  have hz : 0 = ptr := Sum.inl.inj hr
  subst ptr
  exact out

/-- The length word cannot serve as a scalar result, even on empty input. -/
theorem dot_not_free (p : Block) (ret : Reg) (F : D → D → Prop) :
    ¬ RAMLib.Realizes p (entry pairEnc) (RAMLib.Algebraic.slice ret encReal)
      inner (fun _ => 0) F := by
  intro h
  let a : PairInput := ⟨0, 0, 0⟩
  have out := initial_output h a
  rw [encField_encode,outputsSlice_cons] at out
  have bad : (Sum.inl 0 : ℕ ⊕ ℝ) = .inr (inner a) := out.1
  contradiction

/-- A vector program must sometimes change the first input or the output pointer. -/
theorem add_not_free (p : Block) (ret : Reg) (F : D → D → Prop) :
    ¬ RAMLib.Realizes p (entry pairEnc) (RAMLib.Algebraic.slice ret vectorEnc)
      sum (fun _ => 0) F := by
  intro h
  have out := initial_output h ⟨1,fun _ => 1,fun _ => 2⟩
  have bad : (1:ℝ) = 1+2 := Sum.inr.inj ((vector_slice.mp out).2 ⟨0,by decide⟩)
  norm_num at bad

end MatrixAlgorithms.Vector
