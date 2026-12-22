module
public import Algorithms.Machine.Record.Pop

/-! Temporarily save a list of registers at the stack cursor. The
callee can use those registers freely, provided it preserves the
saved interval, the unit register and the advanced stack cursor. -/
@[expose] public section
namespace RAMLib.Algebraic.Record
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w p b : ℕ} {s : Data (model K less) r} {ptr one : Fin r}
    {body : Code (model K less) r}

def withSaved (ptr one : Fin r) (is : List (Fin r)) (body : Code (model K less) r) :
    Code (model K less) r :=
  .seq (emit ptr one is) (.seq body (pop ptr one is))

theorem withSavedAt_spec (is : List (Fin r)) (cur : s.regs ptr = .inl p)
    (unit : s.regs one = .inl 1) (sep : one ≠ ptr) (free : ptr ∉ is)
    (fixed : one ∉ is) (nd : is.Nodup) (room : p+is.length < 2^w)
    (valid : Valid w (is.map s.regs))
    (Q : Data (model K less) r → Prop)
    (run : ∀ d, d.regs ptr = .inl (p+is.length) → Frame (M := model K less) {ptr} (Set.Ico p (p+is.length)) s d →
      ∃ u, ExecWithin w body d u b ∧ u.regs ptr = d.regs ptr ∧ u.regs one = d.regs one ∧
        (∀ i, p ≤ i → i < p+is.length → u.mem i = d.mem i) ∧ Q u) :
    ∃ t, ExecWithin w (withSaved ptr one is body) s t (b+4*is.length) ∧
      t.regs ptr = s.regs ptr ∧ is.map t.regs = is.map s.regs ∧
      ∃ u, Q u ∧ Frame (M := model K less) (insert ptr {i | i ∈ is}) ∅ u t := by
  obtain ⟨d,push,after,data,keep,mem⟩ := emit_spec is cur unit sep free room rfl valid
  obtain ⟨u,go,sp,one',safe,post⟩ := run d after
    ⟨keep,fun i hi => mem i (by simp [Set.mem_Ico] at hi; omega)⟩
  obtain ⟨t,back,done,regs,rest,eq⟩ := pop_spec is (sp.trans after)
    (one'.trans ((keep one sep).trans unit)) sep free fixed nd room (List.length_map ..)
    (data.frame (by simpa using safe)) valid
  refine ⟨t,(push.within.seq (go.seq back.within)).mono (by omega),done.trans cur.symm,regs,
    u,post,?_,fun i _ => congrFun eq i⟩
  intro i hi
  simp only [Set.mem_insert_iff,Set.mem_ofPred_eq,not_or] at hi
  exact rest i hi.1 hi.2

theorem withSaved_spec (is : List (Fin r)) (cur : s.regs ptr = .inl p)
    (unit : s.regs one = .inl 1) (sep : one ≠ ptr) (free : ptr ∉ is)
    (fixed : one ∉ is) (nd : is.Nodup) (room : p+is.length < 2^w)
    (valid : Valid w (is.map s.regs))
    (Q : Data (model K less) r → Prop)
    (run : ∀ d, Frame (M := model K less) {ptr} (Set.Ico p (p+is.length)) s d →
      ∃ u, ExecWithin w body d u b ∧ u.regs ptr = d.regs ptr ∧ u.regs one = d.regs one ∧
        (∀ i, p ≤ i → i < p+is.length → u.mem i = d.mem i) ∧ Q u) :
    ∃ t, ExecWithin w (withSaved ptr one is body) s t (b+4*is.length) ∧
      t.regs ptr = s.regs ptr ∧ is.map t.regs = is.map s.regs ∧
      ∃ u, Q u ∧ Frame (M := model K less) (insert ptr {i | i ∈ is}) ∅ u t :=
  withSavedAt_spec is cur unit sep free fixed nd room valid Q (fun d _ => run d)

end RAMLib.Algebraic.Record
