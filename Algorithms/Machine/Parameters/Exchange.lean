module
public import Algorithms.Machine.Parameters.Lowering
public import Algorithms.Machine.Algebraic.Exchange.Invoke

/-! Uniform calls with a borrowed memory interval. All address tests
are compiled from the caller's parameters, including the translation
of loads and stores inside nested loops. -/
@[expose] public section
noncomputable section
namespace RAMLib.Parameters
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic
variable {α : Type} {l r m : ℕ} {E : Context α l} {p q k : α → ℕ}

theorem translate_template (hp : Word E p) (hq : Word E q) (hk : Word E k)
    (a : Fin r) :
    Template E (fun x => (Exchange.translate (p x) (q x) (k x) a : CPU (r+1))) := by
  simp only [Exchange.translate,Exchange.check]
  parameter_code <;> parameter_arith

theorem Template.exchange {c : α → CPU r} (hp : Word E p) (hq : Word E q) (hk : Word E k)
    (h : Template E c) :
    Template E (fun x => (Exchange.compiler (p x) (q x) (k x)).compile (c x)) := by
  refine h.lower (fun x => Exchange.step (p x) (q x) (k x)) (fun _ _ => .skip)
    (Registers.test (Exchange.low r)) ?_ ?_ ?_ (fun _ => .skip)
  · intro o
    cases o with
    | load d a => exact .seq (translate_template hp hq hk a) (.fixed _)
    | store a i => exact .seq (translate_template hp hq hk a) (.fixed _)
    | _ => exact .fixed _
  · intro i f w
    exact .word (Exchange.low r i) w
  · intro i f w
    exact .rational (Exchange.low r i) w

theorem exchange_call (ix : Fin 11 ↪ Fin m) (hp : Word E p) (hq : Word E q) (hk : Word E k)
    (c : CPU r) : Template E (fun x => Exchange.call ix (p x) (q x) (k x) c) :=
  .rename ix (.exchange (hp.add (.const r)) hq hk (.fixed _))

end RAMLib.Parameters
