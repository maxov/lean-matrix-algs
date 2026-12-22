import Algorithms.Machine.Compilation.Compiler.ReadInput

/-! Copy the answer one bit at a time onto the write-only output.
The final blank takes the machine to the halted configuration. -/
namespace BitComplexity.Wire
open Turing Stack
noncomputable section

variable {Q : Type} {t : Q → Row Q} {i j k : Q}

def writer (j : Q) : Row Q := fun h =>
  match h 0 with
  | some b => ⟨0,![.pop,.keep,.keep],some j,some b⟩
  | none => ⟨0,fun _ => .keep,none,none⟩

def saving (w : Word) (j : Q) (s out : Word) :=
  cfg (some j) (boundary w) (Stacks.mk s [] []).tapes out

def done (w out : Word) (Q : Type) :=
  cfg (k := 3) (Q := Q) none (boundary w) (fun _ => []) out

theorem write_output (row : t j = writer j) (i : Q) (w s out : Word) :
    (machine i (table t)).runFrom (saving w j s out) (2*(s.length+1)) =
      done w (out ++ s) Q := by
  induction s generalizing out with
  | nil =>
    let a : Next 3 Bool Q := ⟨0,fun _ => .keep,none,none⟩
    have op := Stack.two (s := j) i (table t) (p := boundary w)
      (x := (Stacks.mk [] [] []).tapes) (y := fun _ => []) (a := a) (by
        rw [blank]; change t j _ = _; rw [row]; rfl) (by
          simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
          exact ⟨.keep _,.keep _,.keep _⟩) out
    exact op.trans (by rw [show a.shift = 0 by rfl,moveInputPos_zero]; rfl)
  | cons b s ih =>
    let a : Next 3 Bool Q := ⟨0,![.pop,.keep,.keep],some j,some b⟩
    have op := Stack.two (s := j) i (table t) (p := boundary w)
      (x := (Stacks.mk (b::s) [] []).tapes) (y := (Stacks.mk s [] []).tapes)
      (a := a) (by rw [blank]; change t j _ = _; rw [row]; rfl) (by
        simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
        exact ⟨.pop _ _,.keep _,.keep _⟩) out
    have step : (machine i (table t)).runFrom (saving w j (b::s) out) 2 =
        saving w j s (out ++ [b]) :=
      op.trans (by rw [show a.shift = 0 by rfl,moveInputPos_zero]; rfl)
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,MultiTapeTM.runFrom_add,step,ih]
    simp

end
end BitComplexity.Wire
