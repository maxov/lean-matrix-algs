module
public import Algorithms.Machine.Parameters.Bank
public import Algorithms.Machine.Algebraic.Winner

/-! Compile a template to a single deterministic program. Each evaluation
of a literal spends at most a polylogarithmic number of instructions.
The simulation compares the resulting programs inside arbitrary online
continuations. -/
@[expose] public section
noncomputable section
namespace RAMLib.Parameters
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic Registers
variable {α : Type} {p r q : ℕ} {E : Context α p} {a b : α → CPU r}
open Online

theorem Computes.literal {v : α → Cell} (h : Computes E v)
    (i : Fin r) (o : α → Op real r) (l : ℕ)
    (load : ∀ x w, width (E.size x) l ≤ w → ∀ u : State r,
      Exec w (.op (o x)) u (u.set i (v x)) 1)
    (copy : ∀ x w, width (E.size x) l ≤ w → ∀ {q} (u : State q) (j d : Fin q),
      u.regs j = v x → Exec w (.op (.copy d j)) u (u.set d (v x)) 1) :
    ∃ k, Compiles E (fun x => .op (o x)) k := by
  obtain ⟨k,h⟩ := h
  refine ⟨k+l+1,?_⟩
  intro q room
  have le : r ≤ q := by omega
  let j : Fin q := ⟨r+p,by omega⟩
  obtain ⟨c,hc⟩ := h q r (r+p) le_rfl (by omega)
  refine ⟨.seq c (.op (.copy (initial le i) j)),fun x s wide => ?_⟩
  have small := (width_mono (by omega : l ≤ k+l+1)).trans wide
  apply Flat.Sim.op
  intro u y rel t run
  obtain rfl := (Cslib.Program.Exec.unique run (load x s.width small u)).1
  obtain ⟨z,ex,out,keep⟩ := hc x s.width ((width_mono (by omega : k ≤ k+l+1)).trans wide) y rel.args
  have move := copy x s.width small z j (initial le i) out
  refine ⟨_,(ex.seq move.within).mono ?_,(rel.keep keep).set i _⟩
  exact (Nat.add_le_add_left (one_le_time (n := E.size x) (k := 0)) _).trans
    (time_add (by omega) (by omega))

theorem Word.literal {f : α → ℕ} (h : Word E f) (i : Fin r) :
    ∃ k, Compiles E (fun x => .op (.const i (.word (f x)))) k := by
  obtain ⟨k,hk⟩ := fits h.poly
  exact h.eval.literal i (fun x => .const i (.word (f x))) k
    (fun x w wide _ => exec_word (hk x w wide))
    (fun x w wide _ _ _ _ v => exec_copy v (hk x w wide))

theorem Field.literal {f : α → ℚ} (h : Field E f) (i : Fin r) :
    ∃ k, Compiles E (fun x => .op (.const i (.rational (f x)))) k := by
  unfold Field at h
  exact h.literal i (fun x => .const i (.rational (f x))) 0
    (fun x w _ _ => exec_rational w (f x))
    (fun _ _ _ _ _ _ _ v => exec_realCopy v)

theorem Template.compile (h : Template E a) : ∃ k, Compiles E a k := by
  induction h with
  | skip => exact ⟨0,fun _ _ => ⟨.skip,fun _ _ _ => .skip⟩⟩
  | op o =>
    refine ⟨0,?_⟩
    intro q room
    have le : r ≤ q := by omega
    exact ⟨.op (Registers.op (initial le) o),fun x s _ => Linked.op E x le s o one_le_time⟩
  | word i a => exact a.literal i
  | rational i a => exact a.literal i
  | seq _ _ l h | branch _ _ _ l h =>
    obtain ⟨m,hm⟩ := l
    obtain ⟨n,hn⟩ := h
    refine ⟨max m n,?_⟩
    intro q room
    obtain ⟨c,hc⟩ := hm.mono (le_max_left m n) q room
    obtain ⟨d,hd⟩ := hn.mono (le_max_right m n) q room
    first
    | exact ⟨.seq c d,fun x s w => .cpuSeq (hc x s w) (hd x s w)⟩
    | rename_i t _ _ _ _
      exact ⟨.branch (test (initial (by omega : r ≤ q)) t) c d,fun x s w =>
        .cpuBranch (Linked.tests E x _ s t) (hc x s w) (hd x s w)⟩
  | loop t _ h | loopUntil t _ h =>
    obtain ⟨k,hk⟩ := h
    refine ⟨k,?_⟩
    intro q room
    obtain ⟨c,hc⟩ := hk q room
    let f := test (initial (by omega : r ≤ q)) t
    first
    | exact ⟨.loop f c,fun x s w => .cpuLoop (Linked.tests E x _ s t) (hc x s w)⟩
    | exact ⟨.loopUntil f c,fun x s w => .cpuUntil (Linked.tests E x _ s t) (hc x s w)⟩

end RAMLib.Parameters
