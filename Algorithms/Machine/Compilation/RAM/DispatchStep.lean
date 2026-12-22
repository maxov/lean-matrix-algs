import Algorithms.Machine.Compilation.RAM.Dispatch

/-! Refinement of one fetched instruction, including the returned
register and its store. The compiler needs no width input. -/
namespace BitComplexity.Wire.RAM
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

open Cell

variable {r n w : ℕ}

def Agrees (c : Cursor) (z : Bool × Cursor) : Outcome M r → Prop
  | .next t => z.1 = true ∧ state z.2 = t
  | .halt v => z.1 = false ∧ z.2.2 = c.2 ∧ val (read c.2.1 z.2.1) = v
  | .fault => True

theorem agrees (p : Program M r) (w : ℕ) (c : Cursor) :
    Agrees c (dispatch p 0 c) (step w p (state c)) := by
  obtain ⟨i,s⟩ := c
  unfold step
  split
  · cases h : p[(state (r := r) (i,s)).pc]? with
    | none => trivial
    | some o =>
      change p[i]? = some o at h
      have eq := dispatch_eq h 0 s
      rw [Nat.zero_add] at eq
      rw [eq]
      cases o <;> dsimp only
      case jump =>
        unfold Outcome.continue
        split <;> first | exact ⟨rfl,rfl⟩ | trivial
      case halt =>
        split <;> first | exact ⟨rfl,rfl,rfl⟩ | trivial
      case op o =>
        cases e : o.eval w (state (r := r) (i,s)).data with
        | none => trivial
        | some d =>
          dsimp only [Outcome.continue]
          split
          · exact ⟨rfl,congrArg (State.mk (i+1)) (update_eq (s := s) o e)⟩
          trivial
      case branch c j =>
        cases e : c.eval w (state (r := r) (i,s)).data with
        | none => trivial
        | some b =>
          rw [instruction,test_eq (s := s) c e]
          cases b <;> simp only [Outcome.continue,Bool.false_eq_true,↓reduceIte] <;>
            split <;> first | exact ⟨rfl,rfl⟩ | trivial
  trivial

end
end BitComplexity.Wire.RAM
