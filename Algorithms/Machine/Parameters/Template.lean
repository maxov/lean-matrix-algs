module
public import Algorithms.Machine.Parameters.Eval

/-! A family of structured programs in which only literals depend
on the input parameters. The register numbers and control structure
are static. -/
@[expose] public section
noncomputable section
namespace RAMLib.Parameters
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic Registers
variable {α : Type} {p r q : ℕ} {E : Context α p} {a b : α → CPU r}

inductive Template (E : Context α p) : (α → CPU r) → Prop where
  | skip : Template E (fun _ => .skip)
  | op (o : Op real r) : Template E (fun _ => .op o)
  | word (i : Fin r) {f : α → ℕ} (h : Word E f) :
      Template E (fun x => .op (.const i (.word (f x))))
  | rational (i : Fin r) {f : α → ℚ} (h : Field E f) :
      Template E (fun x => .op (.const i (.rational (f x))))
  | seq {a b : α → CPU r} (l : Template E a) (h : Template E b) :
      Template E (fun x => .seq (a x) (b x))
  | branch (t : Cond real r) {a b : α → CPU r} (l : Template E a) (h : Template E b) :
      Template E (fun x => .branch t (a x) (b x))
  | loop (t : Cond real r) {a : α → CPU r} (h : Template E a) :
      Template E (fun x => .loop t (a x))
  | loopUntil (t : Cond real r) {a : α → CPU r} (h : Template E a) :
      Template E (fun x => .loopUntil t (a x))

namespace Template
theorem fixed (c : CPU r) : Template E (fun _ => c) := by
  induction c with
  | skip => exact .skip
  | op => exact .op _
  | seq _ _ l h => exact .seq l h
  | branch _ _ _ l h => exact .branch _ l h
  | loop _ _ h => exact .loop _ h
  | loopUntil _ _ h => exact .loopUntil _ h

theorem rename (u : Fin r ↪ Fin q) (h : Template E a) :
    Template E (fun x => Registers.rename u (a x)) := by
  induction h with
  | skip => exact .skip
  | op o => exact .op (Registers.op u o)
  | word i h => exact .word (u i) h
  | rational i h => exact .rational (u i) h
  | seq _ _ l h => exact .seq l h
  | branch t _ _ l h => exact .branch (test u t) l h
  | loop t _ h => exact .loop (test u t) h
  | loopUntil t _ h => exact .loopUntil (test u t) h

end Template
end RAMLib.Parameters
