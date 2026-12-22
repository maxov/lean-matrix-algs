module
public import Algorithms.Machine.Algebraic.Journal.Append

/-! Instrument only stores to the protected prefix. Tests and all
other operations use the ordinary six-register compiler. -/
@[expose] public section
namespace RAMLib.Algebraic.Journal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} {w lo hi base n : ℕ} {initial mem other : ℕ → ℕ ⊕ K}
variable [Field K] [DecidableEq K] {less : K → K → Option Bool}
local notation "M" => model K less
variable {s t : Data (model K less) 10}
variable {r v p k cap fuel : ℕ} {x y : Data (model K less) r}
local notation "start" => p+r
local notation "stop" => p+r+2^w

def step (op : Op M r) : Code M 10 :=
  let body := Registers.rename low (Spill.step op)
  match op with
  | .store a _ => .seq (Registers.rename low (Spill.fetch 3 a)) <|
      .seq (.branch (belowLength 3 9) append .skip) body
  | _ => body

def compiler : Lowering (Op M r) (Cond M r) (Op M 10) (Cond M 10) :=
  ⟨step,Registers.rename low ∘ Spill.prepare,Registers.test low ∘ Spill.test⟩

theorem size (c : Code M r) : (compiler.compile c).size ≤ 21*c.size := by
  apply Lowering.size _ 20
  · intro a
    cases a <;> exact of_decide_eq_true rfl
  intro b
  cases b
  exact of_decide_eq_true rfl

theorem Holds.basic (h : Holds w v p k cap initial fuel x s) {op : Op M r}
    (run : op.eval w x = some y) (same : ∀ i, i < k → y.mem i = x.mem i) :
    ∃ t, ExecWithin v (Registers.rename low (Spill.step op)) s t 10 ∧
      Holds w v p k cap initial fuel y t := by
  obtain ⟨_,e,next⟩ := h.1.instruction run
  obtain ⟨t,go,out,reg⟩ := Registers.invokeWithin (by decide : 6 ≤ 10) e
  rw [← out] at next
  exact ⟨t,go,h.advance next reg same⟩

theorem Holds.guard (h : Holds w v p k cap initial fuel x s) {b : Cond M r} {a : Bool}
    (eq : b.eval w x = some a) :
    ∃ t, ExecWithin v (compiler.prepare b) s t 20 ∧ Holds w v p k cap initial fuel x t ∧
      (compiler.test b).eval v t = some a := by
  obtain ⟨_,e,next,ok⟩ := h.1.guard eq
  obtain ⟨t,go,out,reg⟩ := Registers.invokeWithin (by decide : 6 ≤ 10) e
  rw [← out] at next ok
  refine ⟨t,go.mono (by decide),h.advance next reg (fun _ _ => rfl),?_⟩
  have test := Registers.test_eval (k := v) low (Spill.test b) t (Registers.view low t)
  rw [Registers.merge_view] at test
  exact test.trans ok

end RAMLib.Algebraic.Journal
