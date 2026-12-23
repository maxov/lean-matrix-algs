module
public import Algorithms.Machine.Parameters.Calls

/-! Lower parameterized code, allowing the compiler itself to use
computed addresses. The test and its register assignment remain static. -/
@[expose] public section
noncomputable section
namespace RAMLib.Parameters
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic Registers
variable {α : Type} {p r q : ℕ} {E : Context α p} {a b : α → CPU r}
open RAMLib.Algebraic
namespace Template

theorem lower (h : Template E a)
    (step : α → Op real r → CPU q) (prepare : α → Cond real r → CPU q)
    (test : Cond real r → Cond real q)
    (op : ∀ o, Template E (fun x => step x o))
    (word : ∀ i f, Word E f → Template E (fun x => step x (.const i (.word (f x)))))
    (rational : ∀ i f, Field E f → Template E (fun x => step x (.const i (.rational (f x)))))
    (pre : ∀ t, Template E (fun x => prepare x t)) :
    Template E (fun x => (Lowering.mk (step x) (prepare x) test).compile (a x)) := by
  induction h with
  | skip => exact .skip
  | op o => exact op o
  | word i h => exact word i _ h
  | rational i h => exact rational i _ h
  | seq _ _ l h => exact .seq l h
  | branch t _ _ l h => exact .seq (pre t) (.branch (test t) l h)
  | loop t _ h => exact .seq (pre t) (.loop (test t) (.seq h (pre t)))
  | loopUntil t _ h => exact .seq (pre t) (.loopUntil (test t) (.seq h (pre t)))

theorem spill (h : Template E a) :
    Template E (fun x => Spill.compiler.compile (a x)) :=
  h.lower (fun _ => Spill.step) (fun _ => Spill.prepare) Spill.test
    (fun _ => .fixed _) (fun _ _ w => .seq (.word 5 w) (.fixed _))
    (fun _ _ w => .seq (.rational 5 w) (.fixed _)) (fun _ => .fixed _)

theorem runAt {f : α → ℕ} (base : Word E f) (h : Template E a) :
    Template E (fun x => Spill.runAt (f x) (a x)) :=
  .seq (.seq (.word 0 base) (.word 1 (base.add (.const r)))) h.spill

theorem runSlice {f : α → ℕ} (base : Word E f) (h : Template E a) (i : Fin r) :
    Template E (fun x => Spill.runSlice (f x) (a x) i) :=
  .seq (runAt base h) (.fixed _)

end Template
end RAMLib.Parameters
