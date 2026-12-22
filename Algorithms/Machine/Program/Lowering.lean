module
public import CslibFrontier.Computability.Program.Structured
public import Mathlib.Data.Nat.Basic

/-! Lower each primitive instruction to a block. Tests can require
a preparation block, which runs once per test, including on loop exit.
Both outcomes must be preserved for partial tests. -/
@[expose] public section
namespace RAMLib
open Cslib.Program

structure Lowering (A B C D : Type*) where
  step : A → Code C D
  prepare : B → Code C D
  test : B → D

namespace Lowering
variable {A B C D : Type*} (p : Lowering A B C D)

def compile : Code A B → Code C D
  | .skip => .skip
  | .op a => p.step a
  | .seq x y => .seq (compile x) (compile y)
  | .branch b x y => .seq (p.prepare b) (.branch (p.test b) (compile x) (compile y))
  | .loop b x => .seq (p.prepare b) (.loop (p.test b) (.seq (compile x) (p.prepare b)))
  | .loopUntil b x => .seq (p.prepare b) (.loopUntil (p.test b) (.seq (compile x) (p.prepare b)))

theorem size (k : ℕ) (step : ∀ a, (p.step a).size ≤ k+1)
    (prep : ∀ b, (p.prepare b).size ≤ k) (c : Code A B) :
    (p.compile c).size ≤ (k+1)*c.size := by
  induction c with
  | skip => simp [compile]
  | op a => simpa [compile] using step a
  | seq x y ix iy =>
    simp only [compile,Code.size,Nat.mul_add]
    omega
  | branch b _ _ _ _ | loop b _ _ | loopUntil b _ _ =>
    have := prep b
    simp only [compile,Code.size,Nat.mul_add,Nat.mul_succ]
    omega

variable {I J : InstructionSet} {q : Lowering I.Op I.Test J.Op J.Test}
    {R : I.Data → J.Data → Prop} {k n : ℕ}

structure Simulates (I J : InstructionSet) (q : Lowering I.Op I.Test J.Op J.Test)
    (R : I.Data → J.Data → Prop) (k : ℕ) : Prop where
  step : ∀ a x y u, I.eval a x = some y → R x u →
    ∃ v, ExecWithin J (q.step a) u v (k+1) ∧ R y v
  yes : ∀ b x u, I.Holds b x → R x u →
    ∃ v, ExecWithin J (q.prepare b) u v k ∧ R x v ∧ J.Holds (q.test b) v
  no : ∀ b x u, I.Rejects b x → R x u →
    ∃ v, ExecWithin J (q.prepare b) u v k ∧ R x v ∧ J.Rejects (q.test b) v

/-- Reserve a bounded resource for each source step. The relation at
index `m` can require enough space for `m` more simulated instructions.
Tests need no additional space. -/
structure Budgeted (I J : InstructionSet) (q : Lowering I.Op I.Test J.Op J.Test)
    (P : ℕ → I.Data → J.Data → Prop) (k : ℕ) : Prop where
  weaken : ∀ {m n x u}, m ≤ n → P n x u → P m x u
  step : ∀ a x y u m, I.eval a x = some y → P (m+1) x u →
    ∃ v, ExecWithin J (q.step a) u v (k+1) ∧ P m y v
  yes : ∀ b x u m, I.Holds b x → P m x u →
    ∃ v, ExecWithin J (q.prepare b) u v k ∧ P m x v ∧ J.Holds (q.test b) v
  no : ∀ b x u m, I.Rejects b x → P m x u →
    ∃ v, ExecWithin J (q.prepare b) u v k ∧ P m x v ∧ J.Rejects (q.test b) v

theorem Budgeted.run {P : ℕ → I.Data → J.Data → Prop} (h : Budgeted I J q P k)
    {x y : I.Data} {u : J.Data} {m : ℕ}
    {c : Code I.Op I.Test} (e : Exec I c x y n) (r : P (m+n) x u) :
    ∃ v, ExecWithin J (q.compile c) u v ((k+1)*n) ∧ P m y v := by
  induction e generalizing u m with
  | skip => exact ⟨_,⟨0,by omega,.skip⟩,r⟩
  | op a => simpa only [compile,Nat.mul_one] using h.step _ _ _ _ _ a r
  | seq _ _ i j =>
    rw [← Nat.add_assoc,Nat.add_right_comm] at r
    obtain ⟨v,e,rv⟩ := i r
    obtain ⟨w,f,rw⟩ := j rv
    rw [Nat.mul_add]
    exact ⟨_,e.seq f,rw⟩
  | branch_pos a _ i =>
    obtain ⟨v,e,rv,ok⟩ := h.yes _ _ _ _ a r
    obtain ⟨w,f,rw⟩ := i (m := m) (h.weaken (by omega) rv)
    exact ⟨_,(e.seq (f.branch_pos ok)).mono (by rw [Nat.mul_succ]; omega),rw⟩
  | branch_neg a _ i =>
    obtain ⟨v,e,rv,ok⟩ := h.no _ _ _ _ a r
    obtain ⟨w,f,rw⟩ := i (m := m) (h.weaken (by omega) rv)
    exact ⟨_,(e.seq (f.branch_neg ok)).mono (by rw [Nat.mul_add,Nat.mul_two]; omega),rw⟩
  | loop_exit a =>
    obtain ⟨v,⟨cost,le,e⟩,rv,ok⟩ := h.no _ _ _ _ a r
    exact ⟨_,⟨cost+2,by omega,e.seq (.loop_exit ok)⟩,h.weaken (by omega) rv⟩
  | loopUntil_exit a =>
    obtain ⟨v,⟨cost,le,e⟩,rv,ok⟩ := h.yes _ _ _ _ a r
    exact ⟨_,⟨cost+1,by omega,e.seq (.loopUntil_exit ok)⟩,h.weaken (by omega) rv⟩
  | loop_iter a _ _ i j =>
    obtain ⟨v,⟨cost,le,e⟩,rv,ok⟩ := h.yes _ _ _ _ a r
    rename_i _ n₂ _ _
    obtain ⟨w,⟨l,lt,f⟩,rw⟩ := i (m := m+n₂) (h.weaken (by omega) rv)
    obtain ⟨z,⟨_,endLe,g⟩,rz⟩ := j rw
    rw [compile] at g
    cases g with
    | seq start rest =>
      refine ⟨_,⟨_,?_,e.seq (.loop_iter ok (f.seq start) rest)⟩,rz⟩
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_two]
      omega
  | loopUntil_iter a _ _ i j =>
    obtain ⟨v,⟨cost,le,e⟩,rv,ok⟩ := h.no _ _ _ _ a r
    rename_i _ n₂ _ _
    obtain ⟨w,⟨l,lt,f⟩,rw⟩ := i (m := m+n₂) (h.weaken (by omega) rv)
    obtain ⟨z,⟨_,endLe,g⟩,rz⟩ := j rw
    rw [compile] at g
    cases g with
    | seq start rest =>
      refine ⟨_,⟨_,?_,e.seq (.loopUntil_iter ok (f.seq start) rest)⟩,rz⟩
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_two]
      omega

theorem Simulates.run (h : Simulates I J q R k) {x y : I.Data} {u : J.Data}
    {c : Code I.Op I.Test} (e : Exec I c x y n) (r : R x u) :
    ∃ v, ExecWithin J (q.compile c) u v ((k+1)*n) ∧ R y v := by
  have budget : Budgeted I J q (fun _ => R) k :=
    ⟨fun _ h => h,fun a x y u _ => h.step a x y u,
      fun b x u _ => h.yes b x u,fun b x u _ => h.no b x u⟩
  exact budget.run (m := 0) e r

end Lowering
end RAMLib
