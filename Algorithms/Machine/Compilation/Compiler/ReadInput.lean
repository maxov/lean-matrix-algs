import Algorithms.Machine.Compilation.Compiler.Translate
import CslibFrontier.Computability.Machines.Turing.MultiTape.Deterministic

/-! Charge the read-only input. Load the left scratch tape in
reverse, then use the ordinary drain row to restore input order. -/
namespace BitComplexity.Wire
open Turing Stack
noncomputable section

variable {Q : Type} {t : Q → Row Q} {i j k : Q}

def loading (w s r : Word) (i : Q) :=
  cfg (some i) (cursor w s) (Stacks.mk [] r []).tapes

theorem load (t : Q → Row Q) (i : Q) (r s : Word) {w : Word} (h : s <:+ w) :
    (machine i (table t)).runFrom (loading w s r i) (2*s.length) =
      mount w i ⟨[],s.reverse ++ r,[]⟩ := by
  induction s generalizing r with
  | nil =>
    have eq : cursor w [] = boundary w := by ext; simp [cursor,boundary]
    simp [loading,mount,eq,MultiTapeTM.runFrom]
  | cons b s ih =>
    obtain ⟨tail,moved⟩ := (Consumes.read b s).next h
    let x := (Stacks.mk [] r []).tapes
    let y := (Stacks.mk [] (b::r) []).tapes
    let a : Next 3 Bool Q := ⟨1,![.keep,.push b,.keep],some i,none⟩
    have step : (machine i (table t)).runFrom (loading w (b::s) r i) 2 =
        loading w s (b::r) i := by
      have op := Stack.two (s := i) i (table t) (p := cursor w (b::s))
        (x := x) (y := y) (a := a) (by rw [Stack.symbol _ _ h]; rfl) (by
          simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
          exact ⟨.keep _,.push _ _,.keep _⟩)
      exact op.trans (by rw [show a.shift = 1 by rfl,moved]; rfl)
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,MultiTapeTM.runFrom_add,step,ih _ tail]
    simp

theorem read_input (row : t i = drain i j) (w : Word) :
    (machine i (table t)).runFrom ((machine i (table t)).initCfg w) (4*w.length+2) =
      mount w j ⟨w,[],[]⟩ := by
  have start : (machine i (table t)).initCfg w = loading w w [] i := by
    change Cfg.init (Sum.inl i : Control 3 Bool Q) w = _
    rw [Stack.init]
    unfold loading
    rw [show cursor w w = 1 by ext; simp [cursor]]
    congr 1
    apply funext
    simp [Stacks.tapes,Fin.forall_fin_succ]
  have x := load t i [] w (List.suffix_refl _)
  rw [List.append_nil] at x
  have y := rewind row [] w.reverse [] i w
  simp at y
  rw [show 4*w.length+2 = 2*w.length + 2*(w.length+1) by omega,MultiTapeTM.runFrom_add,start,x]
  exact y

end
end BitComplexity.Wire
