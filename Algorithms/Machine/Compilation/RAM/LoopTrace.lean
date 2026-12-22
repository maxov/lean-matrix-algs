import Algorithms.Machine.Compilation.RAM.DispatchStep

/-! The loop consumes a live bit and dispatches. Halt returns
a false bit and a cursor containing the chosen register index.
The iteration count is used only for the proof. -/
namespace BitComplexity.Wire.RAM
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

open Cell

variable {r n w : ℕ}

variable {p : Program M r} {s t : State M r} {v : ℕ ⊕ ℚ}

def result (z : Cursor) := read z.2.1 z.1

theorem dispatch_run {c : Cursor} {b d}
    (h : dispatch p 0 c = (b,d)) :
    ∃ l, Paid (dispatchCode p 0).code (encode c) (b::encode d) l := by
  obtain ⟨l,k⟩ := (dispatchCode p 0).runs c []
  rw [h,List.append_nil,List.append_nil] at k
  exact ⟨l,k⟩

theorem trace (run : Runs w p s t n) (halt : step w p t = .halt v)
    {c : Cursor} (start : state c = s) :
    ∃ z l, decode z.2 = t.data ∧ val (result z) = v ∧
      Paid.Bounded (dispatchCode p 0).code (true::encode c) (encode z) l (n+1) := by
  induction run using Relation.RelatesInSteps.head_induction_on generalizing c with
  | hrefl =>
    have g := agrees p w c
    rw [start,halt] at g
    cases h : dispatch p 0 c with
    | mk b z =>
      rw [h] at g
      obtain ⟨rfl,store,value⟩ := g
      obtain ⟨l,a⟩ := dispatch_run h
      refine ⟨z,_,?_,?_,Paid.Bounded.loop a .stop⟩
      · rw [store,← start]; rfl
      · unfold result; rw [store]; exact value
  | hhead next _ ih =>
    have g := agrees p w c
    unfold Cslib.GenericRAM.Next at next
    rw [start,next] at g
    cases h : dispatch p 0 c with
    | mk b d =>
      rw [h] at g
      obtain ⟨rfl,eq⟩ := g
      obtain ⟨_,one⟩ := dispatch_run h
      obtain ⟨z,l,data,out,rest⟩ := ih eq
      exact ⟨z,_,data,out,Paid.Bounded.loop one rest⟩

end
end BitComplexity.Wire.RAM
