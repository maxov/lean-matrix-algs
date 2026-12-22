module
public import Algorithms.Machine.Algebraic.Journal.Push

/-! The store guard is checked on the original relative address,
including when the address register is also the source. -/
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

theorem Holds.store (h : Holds w v p k cap initial (fuel+1) x s) {a i : Fin r}
    (run : (Op.store a i).eval w x = some y) :
    ∃ t, ExecWithin v (step (.store a i)) s t 21 ∧ Holds w v p k cap initial fuel y t := by
  have data := run
  simp only [Op.eval,model,Option.bind_eq_some_iff,Option.ite_none_right_eq_some,
    Option.some.injEq] at data
  obtain ⟨j,addr,valid,rfl⟩ := data
  obtain ⟨eq,lt⟩ := Spill.address_eq addr
  obtain ⟨u,read,next,idx⟩ := h.fetch eq lt
  obtain ⟨_,_,_,fit,_⟩ := h.2.history
  have bound := h.2.size
  have test := wordLt_eval (by omega : j < 2^v) (by omega) idx next.2.count
  by_cases small : j < k
  · obtain ⟨_,t,record,⟨_,le,write⟩,out⟩ := next.push idx small valid run
    refine ⟨t,⟨_,?_,read.seq ((Cslib.Program.Exec.branch_pos
      (test.trans (congrArg some (decide_eq_true small))) record).seq write)⟩,out⟩
    omega
  obtain ⟨t,⟨_,le,go⟩,out⟩ := next.basic run (by
    intro l hl
    simp [Data.write,show l ≠ j by omega])
  refine ⟨t,⟨_,?_,read.seq ((Cslib.Program.Exec.branch_neg
    (test.trans (congrArg some (decide_eq_false small))) .skip).seq go)⟩,out.weaken (by omega)⟩
  omega

theorem Holds.instruction (h : Holds w v p k cap initial (fuel+1) x s) {op : Op M r}
    (run : op.eval w x = some y) :
    ∃ t, ExecWithin v (step op) s t 21 ∧ Holds w v p k cap initial fuel y t := by
  cases op with
  | store => exact h.store run
  | _ =>
    have same : y.mem = x.mem := by
      simp only [Op.eval,model,Data.put,Data.move,Option.bind_eq_some_iff,
        Option.ite_none_right_eq_some,Option.some.injEq] at run
      repeat obtain ⟨_,run⟩ := run
      rfl
    obtain ⟨t,go,out⟩ := h.basic run (fun i _ => congrFun same i)
    exact ⟨t,go.mono (by decide),out.weaken (by omega)⟩

end RAMLib.Algebraic.Journal
