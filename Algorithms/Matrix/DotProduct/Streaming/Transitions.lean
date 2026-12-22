import Algorithms.Matrix.DotProduct.Streaming.TapeState

/-! Each successful arithmetic transition is realized by the fixed
CSLib controller. Halting configurations remain halted. -/
namespace BitComplexity.Bit
open Turing Stack
noncomputable section

def Follows (x y : Snapshot) : Prop :=
  match x.state with
  | none => x = y
  | some q =>
    let a := controller q x.rest.head? (fun i => (x.work i).head?)
    a.state = y.state ∧ Consumes a.shift x.rest y.rest ∧
      ∀ i, (a.edits i).Changes (x.work i) (y.work i)

theorem follows (c : Config) (good : step c ≠ .fault) : Follows (snap c) (snap (step c)) := by
  cases c
  case' ready s a z =>
    cases s
    case' cons b s =>
      cases b
      case' signs u v => cases u <;> cases v
      all_goals try contradiction
  case' readX s f x a z =>
    cases s
    case nil => contradiction
    case' cons b s => cases b <;> first | contradiction | cases f
  case' readY s f x y a z =>
    cases s
    case nil => contradiction
    case' cons b s => cases b <;> first | contradiction | cases f
  case' multiply s f x y a z =>
    cases x
    case' nil => cases y <;> cases f
    case' cons b x => cases b <;> cases f
  case' adding s f x y a z u v c =>
    cases y
    case' nil =>
      cases a
      case' nil => cases f <;> cases c
      case' cons => cases f
    case' cons => cases a <;> cases f
  case' restoreY s f x y z u v => cases u <;> cases f
  case' restoreA s f x y a z v => cases v <;> cases f
  case fault => contradiction
  case halt => rfl
  all_goals
    simp [Follows,snap,step,pack,finish,controller,act,headBit,finishRun,push,Fin.forall_fin_succ]
    repeat' first | apply And.intro | apply Consumes.read | apply Consumes.stay |
      apply Edit.Changes.keep | apply Edit.Changes.push | apply Edit.Changes.pop

theorem advance {x y : Snapshot} (h : Follows x y) {l : Stream} (u : x.rest <:+ l) :
    y.rest <:+ l ∧ tm.runFrom (x.place l) 2 = y.place l := by
  obtain ⟨q,s,m⟩ := x
  cases q with
  | none =>
    change _ = y at h
    subst y
    refine ⟨u,Function.iterate_fixed (tm.step_of_halt rfl) 2⟩
  | some q =>
    obtain ⟨same,consume,edits⟩ := h
    obtain ⟨su,eq⟩ := consume.next u
    have a := Stack.two .ready controller (p := cursor l s) (x := m)
      (congrArg (fun i => controller q i (fun j => (m j).head?)) (symbol (some q) m u)) edits
    refine ⟨su,a.trans ?_⟩
    rw [same,eq,silent]
    rfl

theorem simulate {l : Stream} {c : Config} {p q : Bits} {k : ℕ}
    (u : (snap c).rest <:+ l) (h : step^[k] c = .halt p q) :
    tm.runFrom ((snap c).place l) (2*k) = (snap (.halt p q)).place l := by
  induction k generalizing c with
  | zero => change c = _ at h; subst c; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h
    have valid : step c ≠ .fault := by
      intro bad
      rw [bad,Function.iterate_fixed (show step .fault = .fault by rfl)] at h
      contradiction
    obtain ⟨v,g⟩ := advance (follows c valid) u
    unfold MultiTapeTM.runFrom at *
    rw [Nat.mul_succ,Function.iterate_add_apply,g]
    exact ih v h

end
end BitComplexity.Bit
