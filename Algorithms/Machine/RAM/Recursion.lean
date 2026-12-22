module

public import Algorithms.Machine.Program.Recursion
public import Algorithms.Machine.RAM.Loop
public import Algorithms.Machine.Memory.Frame

/-! Compiling well-founded tail recursion to a single loop. -/
public section
namespace RAMLib.Realizes
open Cslib.GenericRAM

/-- Given a representation of the recursion state and a certified recursive
step, the implementation and its charge follow without a separate potential
or a closed form for the final state. -/
theorem tailRec {M : Model} {r : ℕ} {α : Type*} {body : Code M r} {c : Cond M r}
    {A : Rep M r α} {cost : α → ℕ} {R : Set (Fin r)} {W : Set M.Address}
    (recursion : TailRec α)
    (guard : ∀ k a s, A k a s → c.eval k s = some (recursion.more a))
    (step : Realizes body (fun k a s => A k a s ∧ recursion.more a = true) A
      recursion.next cost (Frame R W)) :
    Realizes (.loop c body) A A recursion.finish
      (fun a => recursion.total (fun x => cost x + 2) a + 2) (Frame R W) := by
  intro k a s hs
  let P (b : α) (t : Data M r) := A k b t ∧ Frame R W s t
  refine recursion.execute (I := instructionSet (M := M) k r) P cost ?_ ?_ ?_
    (show P a s from ⟨hs,Frame.refl s⟩)
  · exact fun b t ht h => (guard k b t ht.1).trans (congrArg some h)
  · exact fun b t ht h => (guard k b t ht.1).trans (congrArg some h)
  · intro b t ht h
    obtain ⟨u,run,out,fr⟩ := step k b t ⟨ht.1,h⟩
    exact ⟨u,run,out,ht.2.trans fr⟩

end RAMLib.Realizes
