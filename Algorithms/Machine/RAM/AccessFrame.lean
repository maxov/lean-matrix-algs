module
public import Algorithms.Machine.RAM.Access

/-! Lift a property of reachable primitive operations to an exit
invariant. In particular, a write set gives a memory frame. -/
public section
namespace RAMLib
open Cslib.GenericRAM
variable {M : Model} {r n : ℕ} {k : M.Config} {p : Code M r} {s t : Data M r}
    {P : Op M r → Data M r → Prop} {W : Set M.Address}

theorem AtOps.invariant (h : AtOps k P p s) (run : Exec k p s t n)
    (I : Data M r → Prop) (start : I s)
    (step : ∀ o d u, P o d → o.eval k d = some u → I d → I u) : I t := by
  refine Cslib.Program.Exec.rec (I := instructionSet (M := M) k r)
    (motive := fun p s t _ _ => AtOps k P p s → I s → I t)
    (@fun _ _ hi => hi) (@fun o d u e allowed => step o d u allowed e)
    ?_ ?_ ?_ (@fun _ _ _ _ _ hi => hi) ?_ (@fun _ _ _ _ _ hi => hi) ?_ run h start
  · intro _ _ _ _ _ _ _ e _ left right ok hi
    rw [AtOps] at ok
    exact right (ok.2 _ _ e) (left ok.1 hi)
  · intro _ _ _ _ _ _ yes _ ih ok hi
    rw [AtOps] at ok
    exact ih (ok.1 yes) hi
  · intro _ _ _ _ _ _ no _ ih ok hi
    rw [AtOps] at ok
    exact ih (ok.2 no) hi
  all_goals
    intro _ _ _ _ _ _ _ g e _ ih rest ok hi
    rw [AtOps] at ok
    apply rest _ (ih (ok _ .refl g) hi)
    rw [AtOps]
    intro d path
    apply ok d
    exact .head ⟨g,_,e⟩ path

theorem WritesIn.frame (h : WritesIn k p s W) (run : ExecWithin k p s t n) :
    Frame Set.univ W s t := by
  obtain ⟨_,_,e⟩ := run
  refine ⟨fun _ hi => (hi trivial).elim,fun a ha => ?_⟩
  refine AtOps.invariant h e (fun d => d.mem a = s.mem a) rfl ?_
  intro o d u ok he prev
  refine Eq.trans ?_ prev
  have single : Exec k (.op o) d u 1 := .op he
  cases o with
  | store addr src =>
    obtain ⟨i,eq,out⟩ := Option.bind_eq_some_iff.mp he
    have inside := ok i eq
    split at out <;> cases out
    exact Function.update_of_ne (show a ≠ i from fun e => ha (e ▸ inside)) _ _
  | _ => exact congrFun (Exec.mem_eq_of_no_store single (by simp)) a

end RAMLib
