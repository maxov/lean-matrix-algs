module
public import Computation.Parameters.Cache.Layout
public import Computation.Algebraic.Winner
public import Computation.Random.Online.Between
public import Computation.Memory.Frame

/-! A cached literal compiles to one register copy. Every deterministic
template therefore admits a unit-cost refinement after initialization. -/
@[expose] public section
noncomputable section
namespace RAMLib.Parameters
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic Registers Online
variable {α : Type} {p r : ℕ} {E : Context α p} {a : α → CPU r}

namespace Cache

def cpu (a : α → CPU r) : Target α r CPU :=
  fun le x s P c => Flat.Refinement s (Match le P) 1 (a x) c

/-- The extra invariant applies even when a source operation would
fault. This matters for bounding draws after a fallible CPU stage. -/
def guarded (a : α → CPU r) : Target α r CPU :=
  fun le x s P c => cpu a le x s P c ∧ Flat.Preserves s P c

private theorem protectedOp {q : ℕ} {P : State q → Prop} (s : Source)
    (safe : Stable r P) (o : Op real q)
    (low : ∀ i, Frame.destination o = some i → i.val < r) :
    Flat.Preserves s P (.op o) := by
  intro x y start step
  have go : Exec s.width (.op o) x y 1 := .op step
  refine safe start fun i hi => Frame.reg_of_untouched go.within i ?_
  intro a ha h
  obtain rfl := List.mem_singleton.mp ha
  exact (low i h).not_ge hi

private theorem protectRename {q : ℕ} {P : State q → Prop} (le : r ≤ q)
    (s : Source) (safe : Stable r P) (o : Op real r) :
    Flat.Preserves s P (.op (Registers.op (initial le) o)) := by
  apply protectedOp s safe
  intro i eq
  have small (j : Fin r) : (initial le j).val < r := j.isLt
  cases o <;> simp only [Registers.op,Frame.destination,Option.some.injEq] at eq <;>
    first | contradiction | subst i; exact small _

private theorem literal {v : α → Cell} (h : Computes E v)
    (i : Fin r) (o : α → Op real r) (l : ℕ)
    (load : ∀ x w, width (E.size x) l ≤ w → ∀ u : State r,
      Exec w (.op (o x)) u (u.set i (v x)) 1)
    (copy : ∀ x w, width (E.size x) l ≤ w → ∀ {q} (u : State q) (j d : Fin q),
      u.regs j = v x → Exec w (.op (.copy d j)) u (u.set d (v x)) 1) :
    Plan E (guarded (fun x => .op (o x))) := by
  obtain ⟨k,compute⟩ := h
  refine ⟨1,max k l,fun q base start room => ?_⟩
  have le : r ≤ q := by omega
  let j : Fin q := ⟨base,by omega⟩
  obtain ⟨init,ok⟩ := compute q r base start (by omega)
  refine ⟨init,.op (.copy (initial le i) j),fun x s wide =>
    ⟨fun y => y.regs j = v x,?_,?_,?_⟩⟩
  · intro y z hy keep
    exact (keep j le_rfl (Nat.lt_succ_self base)).trans hy
  · intro y hy
    have small := (width_mono (le_max_left k l)).trans wide
    obtain ⟨z,run,out,keep⟩ := ok x s.width small y hy
    exact ⟨z,run.mono (by rw [Nat.one_mul]; exact time_mono (le_max_left ..)),keep,out⟩
  intro R safe value
  refine ⟨?_,protectedOp s safe _ ?_⟩
  case refine_2 =>
    intro d eq
    obtain rfl := Option.some.inj eq
    exact i.isLt
  apply Flat.Refinement.op
  intro u y rel t run
  have small := (width_mono (le_max_right k l)).trans wide
  obtain rfl := (Cslib.Program.Exec.unique run (load x s.width small u)).1
  exact ⟨_,(copy x s.width small y j (initial le i) (value y rel.bank)).within,
    rel.set safe i _⟩

theorem word {f : α → ℕ} (h : Word E f) (i : Fin r) :
    Plan E (guarded (fun x => .op (.const i (.word (f x))))) := by
  obtain ⟨k,hk⟩ := fits h.poly
  exact literal h.eval i (fun x => .const i (.word (f x))) k
    (fun x w wide _ => exec_word (hk x w wide))
    (fun x w wide _ _ _ _ v => exec_copy v (hk x w wide))

theorem rational {f : α → ℚ} (h : Field E f) (i : Fin r) :
    Plan E (guarded (fun x => .op (.const i (.rational (f x))))) := by
  exact literal h i (fun x => .const i (.rational (f x))) 0
    (fun x w _ _ => exec_rational w (f x))
    (fun _ _ _ _ _ _ _ v => exec_realCopy v)

end Cache

open Cache in
theorem Template.guarded (h : Template E a) : Plan E (guarded a) := by
  induction h with
  | skip => exact .pure (fun _ => .skip) (fun _ _ _ _ _ => ⟨Flat.Refinement.skip,trivial⟩)
  | op o =>
    exact .pure (fun le => .op (Registers.op (initial le) o))
      (fun le _ s _ safe => ⟨Match.op le safe s o,protectRename le s safe o⟩)
  | word i h => exact Cache.word h i
  | rational i h => exact Cache.rational h i
  | seq _ _ l h =>
    exact l.combine h (fun _ a b => .seq a b)
      (fun _ _ _ _ _ _ _ left right => ⟨Flat.Refinement.seq left.1 right.1,left.2,right.2⟩)
  | branch t _ _ l h =>
    exact l.combine h
      (fun le a b => .branch (test (initial le) t) a b)
      (fun le _ s R _ _ _ left right =>
        ⟨Flat.Refinement.branch (Match.tests le R s t) left.1 right.1,left.2,right.2⟩)
  | loop t _ h =>
    exact h.map (fun le a => .loop (test (initial le) t) a)
      (fun le _ s R _ _ body => ⟨Flat.Refinement.loop (Match.tests le R s t) body.1,body.2⟩)
  | loopUntil t _ h =>
    exact h.map (fun le a => .loopUntil (test (initial le) t) a)
      (fun le _ s R _ _ body => ⟨Flat.Refinement.loopUntil (Match.tests le R s t) body.1,body.2⟩)

open Cache in
theorem Template.cache (h : Template E a) : Plan E (cpu a) :=
  h.guarded.map (fun _ c => c) (fun _ _ _ _ _ _ valid => valid.1)

end RAMLib.Parameters
