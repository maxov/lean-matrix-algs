import BitComplexity.Stacks

/-! The first action erases popped cells and positions all heads.
Finite control remembers the symbols to write in the second action. -/
namespace BitComplexity.Stack
open Turing
noncomputable section

variable {k : ℕ} {α Q : Type}

abbrev Control (k : ℕ) (α Q : Type) := Q ⊕ (Option Q × (Fin k → Option α))

structure Next (k : ℕ) (α Q : Type) where
  shift : SignType
  edits : Fin k → Edit α
  state : Option Q

abbrev Table (k : ℕ) (α Q : Type) :=
  Q → Option α → (Fin k → Option α) → Next k α Q

def machine (start : Q) (table : Table k α Q) : MultiTapeTM k α (Control k α Q) :=
  .ofTr (.inl start) fun q input heads =>
    match q with
    | .inl s =>
      let a := table s input heads
      ⟨a.shift,fun i => (a.edits i).first,none,
        some (.inr (a.state,fun i => (a.edits i).pending))⟩
    | .inr (next,pending) =>
      ⟨0,fun i => ((pending i).map some,0),none,next.map Sum.inl⟩

variable {input : List α}

def cfg (s : Option Q) (p : Fin (input.length+2)) (x : Fin k → List α) :
    Cfg k α (Control k α Q) input :=
  ⟨s.map Sum.inl,p,fun i => cells (x i),fun i => pos (x i),[]⟩

@[simp] theorem heads (s : Option Q) (p : Fin (input.length+2)) (x : Fin k → List α) :
    (cfg s p x).workTapeSymbols = fun i => (x i).head? := by
  funext i
  exact read _

theorem init (s : Q) (input : List α) :
    Cfg.init (k := k) (Sum.inl s : Control k α Q) input =
      cfg (some s) 1 (fun _ => []) := by
  simp [Cfg.init,cfg,cells,pos]

theorem two {s : Q} (start : Q) (table : Table k α Q)
    {p : Fin (input.length+2)} {x y : Fin k → List α} {a : Next k α Q}
    (ha : table s (cfg (some s) p x).inputSymbol (fun i => (x i).head?) = a)
    (h : ∀ i, (a.edits i).Changes (x i) (y i)) :
    (machine start table).runFrom (cfg (some s) p x) 2 =
      cfg a.state (moveInputPos p a.shift) y := by
  rw [MultiTapeTM.runFrom,Function.iterate_succ_apply,Function.iterate_one]
  rw [MultiTapeTM.step_of_state (cfg := cfg (some s) p x) (q := .inl s) rfl]
  simp only [machine,MultiTapeTM.tr_ofTr,heads,ha]
  rw [MultiTapeTM.step_of_state (q := .inr (a.state,fun i => (a.edits i).pending)) rfl]
  simp only [MultiTapeTM.tr_ofTr]
  refine Cfg.ext rfl ?_ ?_ ?_ rfl
  · exact moveInputPos_zero _
  · funext i
    simp only [Action.apply,cfg,Edit.move (h i)]
    have e := Edit.write (h i)
    cases eq : (a.edits i).pending <;> rw [eq] at e <;> exact e
  · funext i
    simp only [Action.apply,cfg,SignType.cast,add_zero]
    exact Edit.move (h i)

end
end BitComplexity.Stack
