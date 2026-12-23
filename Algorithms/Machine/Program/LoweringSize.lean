module
public import Algorithms.Machine.Program.Lowering

/-! Two instruction lowerings need only agree on the lengths of
individual instructions and test preparations to have equal code size. -/
@[expose] public section
namespace RAMLib.Lowering
open Cslib.Program

theorem size_eq {A B C D E F : Type*} (p : Lowering A B C D) (q : Lowering A B E F)
    (ops : ∀ a, (p.step a).size = (q.step a).size)
    (tests : ∀ b, (p.prepare b).size = (q.prepare b).size) (c : Code A B) :
    (p.compile c).size = (q.compile c).size := by
  induction c <;> simp_all only [compile,Code.size]

end RAMLib.Lowering
