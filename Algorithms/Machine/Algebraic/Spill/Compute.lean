module
public import Algorithms.Machine.Algebraic.Spill.Code

/-! Source evaluations certify that the inputs and results of each
arithmetic instruction fit. The target can use a larger word width. -/
public section
namespace RAMLib.Algebraic.Spill
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
local notation "M" => model K less
variable {r w v p : ℕ} {x y : Data (model K less) r} {s t : Data (model K less) 6} {frame : ℕ → ℕ ⊕ K}

theorem inputs_eq (o : Operation) (args : Fin o.arity → Fin r)
    (l : s.regs 3 = x.regs (args (first o))) (h : s.regs 4 = x.regs (args (last o))) :
    s.regs ∘ inputs o = x.regs ∘ args := by
  funext i
  by_cases z : i.val = 0
  · have eq : i = first o := Fin.ext z
    rw [Function.comp_apply,inputs,ite_eq_left z,Function.comp_apply,eq,l]
  have n : o.arity ≤ 2 := by cases o <;> decide
  have eq : i = last o := Fin.ext (show i.val = o.arity-1 by omega)
  rw [Function.comp_apply,inputs,ite_eq_right z,Function.comp_apply,eq,h]

namespace Holds
variable (h : Holds w v p frame x s)
include h

theorem compute (o : Operation) (args : Fin o.arity → Fin r) (d : Fin r) {a : ℕ ⊕ K}
    (valid : ∀ i, admissible w (x.regs (args i)) = true)
    (eq : evalOp o (x.regs ∘ args) = some a) (ok : admissible w a = true) :
    ∃ t, Exec v (step (.alu o d args)) s t 10 ∧ Holds w v p frame (x.set d a) t := by
  obtain ⟨u,read,hu,l,r⟩ := h.pair (valid (first o)) (valid (last o))
  have run : Exec w (.op (.alu o 5 (inputs o))) u (u.set 5 a) 1 := by
    apply Cslib.Program.Exec.op
    change (@Op.alu M 6 o 5 (inputs o)).eval w u = _
    rw [Op.eval,inputs_eq o args l r]
    simp only [model,Data.put,Option.bind_eq_some_iff,Option.ite_none_right_eq_some,
      Option.some.injEq]
    exact ⟨a,⟨valid,eq⟩,ok,rfl⟩
  obtain ⟨t,out,ht⟩ := (hu.scratch (i := 5) (by decide) a).save_slot d rfl ok
  exact ⟨t,read.seq ((widen h.wide run).seq out),ht⟩

theorem literal (d : Fin r) (c : Const) {a : ℕ ⊕ K}
    (eq : constant c = some a) (ok : admissible w a = true) :
    ∃ t, Exec v (step (.const d c)) s t 4 ∧ Holds w v p frame (x.set d a) t := by
  have run : Exec w (.op (.const 5 c)) s (s.set 5 a) 1 := by
    apply Cslib.Program.Exec.op
    change (@Op.const M 6 5 c).eval w s = _
    simp [Op.eval,model,Data.put,eq,ok]
  obtain ⟨t,out,ht⟩ := (h.scratch (i := 5) (by decide) a).save_slot d rfl ok
  exact ⟨t,(widen h.wide run).seq out,ht⟩

theorem guard {b : Cond M r} {a : Bool} (eq : b.eval w x = some a) :
    ∃ t, ExecWithin v (prepare b) s t 9 ∧ Holds w v p frame x t ∧
      (test b).eval v t = some a := by
  cases b with
  | test op args =>
    simp only [Cond.eval,model,Option.ite_none_right_eq_some] at eq
    obtain ⟨t,read,ht,l,r⟩ := h.pair (eq.1 0) (eq.1 1)
    have same : t.regs ∘ ![3,4] = x.regs ∘ args := by
      funext i
      exact Fin.cases l (fun j => Fin.cases r (fun k => Fin.elim0 k) j) i
    refine ⟨t,⟨6,by decide,read⟩,ht,?_⟩
    rw [test,Cond.eval,same]
    simp only [model,Option.ite_none_right_eq_some]
    exact ⟨fun i => wider h.wide (eq.1 i),eq.2⟩

end Holds
end RAMLib.Algebraic.Spill
