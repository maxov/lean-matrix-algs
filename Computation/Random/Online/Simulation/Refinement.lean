module
public import Computation.Random.Online.Simulation.CPU

/-!
# Instruction replacement inside deterministic blocks

Compile each operation to a possibly longer block and translate the tests.
The same refinement yields an online comparison in arbitrary continuations
and a deterministic execution bound. The latter allows an exact accounting
of random draws when compiled blocks flank an unchanged sampler.
-/
@[expose] public section
noncomputable section
namespace RAMLib.Online.Flat
open Cslib Cslib.GenericRAM.Algebraic
variable {r q : ℕ}

inductive Refinement (s : Source) (R : Data r → Data q → Prop) (D : ℕ) :
    CPU r → CPU q → Prop where
  | skip : Refinement s R D .skip .skip
  | op {o : GenericRAM.Op real r} {w : CPU q}
      (run : ∀ x y, R x y → ∀ t, GenericRAM.Exec s.width (.op o) x t 1 →
        ∃ v, GenericRAM.ExecWithin s.width w y v D ∧ R t v) :
      Refinement s R D (.op o) w
  | seq {a b : CPU r} {c d : CPU q}
      (l : Refinement s R D a c) (h : Refinement s R D b d) :
      Refinement s R D (.seq a b) (.seq c d)
  | branch {f : GenericRAM.Cond real r} {g : GenericRAM.Cond real q}
      {a b : CPU r} {c d : CPU q} (test : Tests s R f g)
      (yes : Refinement s R D a c) (no : Refinement s R D b d) :
      Refinement s R D (.branch f a b) (.branch g c d)
  | loop {f : GenericRAM.Cond real r} {g : GenericRAM.Cond real q}
      {a : CPU r} {c : CPU q} (test : Tests s R f g) (body : Refinement s R D a c) :
      Refinement s R D (.loop f a) (.loop g c)
  | loopUntil {f : GenericRAM.Cond real r} {g : GenericRAM.Cond real q}
      {a : CPU r} {c : CPU q} (test : Tests s R f g) (body : Refinement s R D a c) :
      Refinement s R D (.loopUntil f a) (.loopUntil g c)

namespace Refinement
variable {s : Source} {R : Data r → Data q → Prop} {D K n : ℕ}
    {a : CPU r} {c : CPU q} {x t : Data r} {y : Data q}

theorem online (h : Refinement s R D a c) : Sim s R (.cpu a) (.cpu c) D 0 := by
  induction h with
  | skip => exact .skip
  | op run => exact .op run
  | seq _ _ l h => exact .cpuSeq l h
  | branch test _ _ l h => exact .cpuBranch test l h
  | loop test _ h => exact .cpuLoop test h
  | loopUntil test _ h => exact .cpuUntil test h

theorem mono (h : Refinement s R D a c) (le : D ≤ K) : Refinement s R K a c := by
  induction h with
  | skip => exact .skip
  | op run =>
    refine .op (fun x y rel t go => ?_)
    obtain ⟨v,ex,out⟩ := run x y rel t go
    exact ⟨_,ex.mono le,out⟩
  | seq _ _ l h => exact .seq l h
  | branch test _ _ l h => exact .branch test l h
  | loop test _ h => exact .loop test h
  | loopUntil test _ h => exact .loopUntil test h

theorem exec (h : Refinement s R D a c) (pos : 1 ≤ D) (rel : R x y)
    (run : GenericRAM.Exec s.width a x t n) :
    ∃ v, GenericRAM.ExecWithin s.width c y v (D*n) ∧ R t v := by
  refine Cslib.Program.Exec.rec
    (motive := fun a x t n _ => ∀ {c y}, Refinement s R D a c → R x y →
      ∃ v, GenericRAM.ExecWithin s.width c y v (D*n) ∧ R t v)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run h rel
  · intro _ _ _ h rel
    cases h
    exact ⟨_,⟨0,by omega,.skip⟩,rel⟩
  · intro _ _ _ go _ _ h rel
    cases h with
    | op ok => rw [Nat.mul_one]; exact ok _ _ rel _ (.op go)
  · intro _ _ _ _ _ _ _ _ _ l r _ _ h rel
    cases h with
    | seq p u =>
      obtain ⟨v,first,mid⟩ := l p rel
      obtain ⟨z,last,out⟩ := r u mid
      rw [Nat.mul_add]
      exact ⟨_,first.seq last,out⟩
  · intro _ _ _ _ _ _ yes _ ih _ _ h rel
    cases h with
    | branch test left _ =>
      obtain ⟨v,⟨i,le,go⟩,out⟩ := ih left rel
      rw [Nat.mul_add,Nat.mul_one]
      exact ⟨v,⟨i+1,by omega,.branch_pos ((test _ _ rel).trans yes) go⟩,out⟩
  · intro _ _ _ _ _ _ no _ ih _ _ h rel
    cases h with
    | branch test _ right =>
      obtain ⟨v,⟨i,le,go⟩,out⟩ := ih right rel
      rw [Nat.mul_add]
      exact ⟨v,⟨i+2,by omega,.branch_neg ((test _ _ rel).trans no) go⟩,out⟩
  · intro _ _ _ no _ _ h rel
    cases h with
    | loop test _ => exact ⟨_,⟨2,by omega,.loop_exit ((test _ _ rel).trans no)⟩,rel⟩
  · intro _ _ _ _ _ _ _ yes _ _ l r _ _ h rel
    cases h with
    | loop test body =>
      obtain ⟨v,⟨i,le,first⟩,mid⟩ := l body rel
      obtain ⟨z,⟨j,bound,last⟩,out⟩ := r (.loop test body) mid
      rw [Nat.mul_add,Nat.mul_add]
      exact ⟨z,⟨i+j+2,by omega,.loop_iter ((test _ _ rel).trans yes) first last⟩,out⟩
  · intro _ _ _ yes _ _ h rel
    cases h with
    | loopUntil test _ => exact ⟨_,⟨1,by omega,.loopUntil_exit ((test _ _ rel).trans yes)⟩,rel⟩
  · intro _ _ _ _ _ _ _ no _ _ l r _ _ h rel
    cases h with
    | loopUntil test body =>
      obtain ⟨v,⟨i,le,first⟩,mid⟩ := l body rel
      obtain ⟨z,⟨j,bound,last⟩,out⟩ := r (.loopUntil test body) mid
      rw [Nat.mul_add,Nat.mul_add]
      exact ⟨z,⟨i+j+2,by omega,.loopUntil_iter ((test _ _ rel).trans no) first last⟩,out⟩

theorem within (h : Refinement s R D a c) (pos : 1 ≤ D) (rel : R x y)
    (run : GenericRAM.ExecWithin s.width a x t n) :
    ∃ v, GenericRAM.ExecWithin s.width c y v (D*n) ∧ R t v := by
  obtain ⟨i,le,ex⟩ := run
  obtain ⟨v,go,out⟩ := h.exec pos rel ex
  exact ⟨_,go.mono (Nat.mul_le_mul_left _ le),out⟩

end Refinement
end RAMLib.Online.Flat
