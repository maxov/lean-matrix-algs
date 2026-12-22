import Algorithms.Machine.Turing.Stacks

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
  output : Option α := none

abbrev Table (k : ℕ) (α Q : Type) :=
  Q → Option α → (Fin k → Option α) → Next k α Q

def machine (start : Q) (table : Table k α Q) : MultiTapeTM k α (Control k α Q) :=
  .ofTr (.inl start) fun q input heads =>
    match q with
    | .inl s =>
      let a := table s input heads
      ⟨a.shift,fun i => (a.edits i).first,a.output,
        some (.inr (a.state,fun i => (a.edits i).pending))⟩
    | .inr (next,pending) =>
      ⟨0,fun i => ((pending i).map some,0),none,next.map Sum.inl⟩

variable {input : List α}

def cfg (s : Option Q) (p : Fin (input.length+2)) (x : Fin k → List α) (out : List α := []) :
    Cfg k α (Control k α Q) input :=
  ⟨s.map Sum.inl,p,fun i => cells (x i),fun i => pos (x i),out⟩

@[simp] theorem heads (s : Option Q) (p : Fin (input.length+2)) (x : Fin k → List α) (out : List α := []) :
    (cfg s p x out).workTapeSymbols = fun i => (x i).head? := by
  funext i
  exact read _

theorem init (s : Q) (input : List α) :
    Cfg.init (k := k) (Sum.inl s : Control k α Q) input =
      cfg (some s) 1 (fun _ => []) := by
  simp [Cfg.init,cfg,cells,pos]

theorem two {s : Q} (start : Q) (table : Table k α Q)
    {p : Fin (input.length+2)} {x y : Fin k → List α} {a : Next k α Q}
    (ha : table s (cfg (some s) p x).inputSymbol (fun i => (x i).head?) = a)
    (h : ∀ i, (a.edits i).Changes (x i) (y i)) (out : List α := []) :
    (machine start table).runFrom (cfg (some s) p x out) 2 =
      cfg a.state (moveInputPos p a.shift) y (out ++ a.output.toList) := by
  rw [MultiTapeTM.runFrom,Function.iterate_succ_apply,Function.iterate_one]
  rw [MultiTapeTM.step_of_state (cfg := cfg (some s) p x out) (q := .inl s) rfl]
  have h' : table s (cfg (some s) p x out).inputSymbol (fun i => (x i).head?) = a := ha
  simp only [machine,MultiTapeTM.tr_ofTr,heads,h']
  rw [MultiTapeTM.step_of_state (q := .inr (a.state,fun i => (a.edits i).pending)) rfl]
  simp only [MultiTapeTM.tr_ofTr]
  refine Cfg.ext rfl ?_ ?_ ?_ (by simp [Action.apply,cfg])
  · exact moveInputPos_zero _
  · funext i
    simp only [Action.apply,cfg,Edit.move (h i)]
    have e := Edit.write (h i)
    cases eq : (a.edits i).pending <;> rw [eq] at e <;> exact e
  · funext i
    simp only [Action.apply,cfg,SignType.cast,add_zero]
    exact Edit.move (h i)

inductive Consumes {α : Type} : SignType → List α → List α → Prop
  | stay (s) : Consumes 0 s s
  | read (b s) : Consumes 1 (b::s) s

def cursor (l s : List α) : Fin (l.length+2) := ⟨l.length - s.length + 1, by omega⟩

variable {s l t : List α} {d : SignType}

theorem Consumes.next (h : Consumes d s t) (u : s <:+ l) :
    t <:+ l ∧ moveInputPos (cursor l s) d = cursor l t := by
  cases h with
  | stay => exact ⟨u,moveInputPos_zero _⟩
  | read b s =>
    have len := u.length_le
    refine ⟨(List.suffix_cons _ _).trans u,Fin.ext ?_⟩
    have eq := val_moveInputPos_eq (cursor l (b::t)) 1
    simp only [cursor,List.length_cons,SignType.cast] at eq len ⊢
    omega

theorem symbol (q : Option Q) (x : Fin k → List α) (u : s <:+ l) :
    (cfg q (cursor l s) x).inputSymbol = s.head? := by
  obtain ⟨p,rfl⟩ := u
  cases s with
  | nil => exact inputSymbol_eq_none_of_boundary (.inr (by simp [cfg,cursor]))
  | cons b s =>
    rw [inputSymbolInner p.length (by simp [cfg,cursor]; omega) (by simp)]
    simp

end
end BitComplexity.Stack
