module
public import Computation.Parameters.Bank

/-!
# Caching parameter expressions in a fixed register bank

Evaluate every parameter expression once. The original machine occupies
the first r registers, the measured inputs occupy the next p, and each
compiled fragment receives a disjoint interval above them. Its initializer
may reuse higher scratch, preserving everything below the interval.
The target code reads cached literals at unit cost even in a loop.
-/
@[expose] public section
noncomputable section
namespace RAMLib.Parameters.Cache
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic Registers Online

variable {α : Type} {p r q base k : ℕ} {E : Context α p}
    {P R : State q → Prop} {le : r ≤ q}

/-- The predicate depends only on registers in the indicated interval. -/
def Located (base k : ℕ) (P : State q → Prop) :=
  ∀ ⦃s t⦄, P s → (∀ i : Fin q, base ≤ i.val → i.val < base+k → t.regs i = s.regs i) → P t

def Stable (r : ℕ) (P : State q → Prop) :=
  ∀ ⦃s t⦄, P s → (∀ i : Fin q, r ≤ i.val → t.regs i = s.regs i) → P t

theorem Located.stable (h : Located base k P) (lo : r ≤ base) : Stable r P :=
  fun _ _ ok same => h ok (fun i hi _ => same i (lo.trans hi))

structure Match (le : r ≤ q) (P : State q → Prop) (u : State r) (v : State q) : Prop where
  data : view (initial le) v = u
  bank : P v

theorem Match.set {u : State r} {v : State q} (h : Match le P u v)
    (safe : Stable r P) (i : Fin r) (a : Cell) :
    Match le P (u.set i a) (v.set (initial le i) a) := by
  refine ⟨?_,safe h.bank ?_⟩
  · have eq := Registers.set (initial le) v u i a
    rw [← h.data,merge_view] at eq
    rw [eq,view_merge,h.data]
  intro j hj
  have ne : j ≠ initial le i := fun e => by
    have : j.val = i.val := congrArg Fin.val e
    omega
  simp only [Data.set,Function.update_of_ne ne]

theorem Match.tests (le : r ≤ q) (P : State q → Prop) (s : Source) (f : Cond real r) :
    Flat.Tests s (Match le P) f (test (initial le) f) := by
  intro u v h
  have eq := test_eval (M := real) (k := s.width) (initial le) f v u
  rwa [← h.data,merge_view,h.data] at eq

theorem Match.op (le : r ≤ q) (safe : Stable r P) (s : Source) (o : Op real r) :
    Flat.Refinement s (Match le P) 1 (.op o) (.op (Registers.op (initial le) o)) := by
  apply Flat.Refinement.op
  intro u v h t run
  rw [← h.data] at run
  obtain ⟨z,ex,eq,frame⟩ := invoke le run
  exact ⟨z,ex.within,eq,safe h.bank frame⟩

/-- A compiled artifact can be a deterministic fragment, an online block,
or a tuple of components that must share a literal bank. -/
abbrev Target (α : Type) (r : ℕ) (β : ℕ → Type) :=
  ∀ {q}, r ≤ q → α → Source → (State q → Prop) → β q → Prop

variable {β γ ζ : ℕ → Type} {A : Target α r β} {B : Target α r γ} {C : Target α r ζ}

theorem bank_le {n : ℕ} (start : r+p ≤ base) (room : base+n+k < q) : r ≤ q := by omega

/-- Each literal consumes one permanent register. The evaluator scratch
and the exponent k depend on the largest individual evaluation. The
target accepts stronger invariants on high registers, so two fragments
can use their own caches inside larger programs. -/
def Plan (E : Context α p) (A : Target α r β) :=
  ∃ n k : ℕ, ∀ q base : ℕ, ∀ start : r+p ≤ base, ∀ room : base+n+k < q,
    ∃ (init : CPU q) (code : β q), ∀ x (s : Source), width (E.size x) k ≤ s.width →
      ∃ P : State q → Prop, Located base n P ∧
        (∀ y, Loaded E x r y → ∃ z, ExecWithin s.width init y z (n*time (E.size x) k) ∧
          Keeps base y z ∧ P z) ∧
        ∀ R : State q → Prop, Stable r R → (∀ y, R y → P y) →
          A (bank_le start room) x s R code

namespace Plan

theorem pure (f : ∀ {q}, r ≤ q → β q)
    (run : ∀ {q} (le : r ≤ q) x s R, Stable r R → A le x s R (f le)) :
    Plan E A := by
  refine ⟨0,0,fun q base start room => ⟨.skip,f (by omega),fun x s _ =>
    ⟨fun _ => True,fun _ _ _ _ => trivial,?_,fun R h _ => run _ _ _ _ h⟩⟩⟩
  exact fun y _ => ⟨y,⟨0,Nat.zero_le _,.skip⟩,.refl _ _,trivial⟩

theorem map (a : Plan E A) (f : ∀ {q}, r ≤ q → β q → γ q)
    (run : ∀ {q} (le : r ≤ q) x s R u, Stable r R → A le x s R u → B le x s R (f le u)) :
    Plan E B := by
  obtain ⟨n,k,h⟩ := a
  refine ⟨n,k,fun q base start room => ?_⟩
  obtain ⟨init,code,ok⟩ := h q base start room
  refine ⟨init,f (by omega) code,fun x s w => ?_⟩
  obtain ⟨P,loc,prep,go⟩ := ok x s w
  exact ⟨P,loc,prep,fun R safe sub => run _ _ _ _ _ safe (go R safe sub)⟩

theorem combine (a : Plan E A) (b : Plan E B) (f : ∀ {q}, r ≤ q → β q → γ q → ζ q)
    (run : ∀ {q} (le : r ≤ q) x s R u v, Stable r R →
      A le x s R u → B le x s R v → C le x s R (f le u v)) :
    Plan E C := by
  obtain ⟨m,i,left⟩ := a
  obtain ⟨n,j,right⟩ := b
  refine ⟨m+n,max i j,fun q base start room => ?_⟩
  obtain ⟨init,u,ok⟩ := left q base start (by omega)
  obtain ⟨next,v,rest⟩ := right q (base+m) (by omega) (by omega)
  refine ⟨.seq init next,f (by omega) u v,fun x s w => ?_⟩
  obtain ⟨P,loc,prep,go⟩ := ok x s ((width_mono (le_max_left i j)).trans w)
  obtain ⟨Q,area,load,use⟩ := rest x s ((width_mono (le_max_right i j)).trans w)
  refine ⟨fun y => P y ∧ Q y,?_,?_,fun R safe sub => run _ _ _ _ _ _ safe
    (go R safe fun y h => (sub y h).1) (use R safe fun y h => (sub y h).2)⟩
  · intro y z h keep
    exact ⟨loc h.1 (fun l lo hi => keep l lo (by omega)),
      area h.2 (fun l lo hi => keep l (by omega) (by omega))⟩
  intro y bank
  obtain ⟨m,first,kept,one⟩ := prep y bank
  obtain ⟨z,last,unchanged,two⟩ := load m (bank.keep kept start)
  refine ⟨z,(first.seq last).mono ?_,kept.trans (unchanged.mono (by omega)),
    loc one (fun l _ hi => unchanged.reg l hi),two⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (time_mono (le_max_left ..)))
    (Nat.mul_le_mul_left _ (time_mono (le_max_right ..)))

end Plan

def both (A : Target α r β) (B : Target α r γ) : Target α r (fun q => β q × γ q) :=
  fun le x s P c => A le x s P c.1 ∧ B le x s P c.2

theorem Plan.zip (a : Plan E A) (b : Plan E B) : Plan E (both A B) :=
  a.combine b (fun _ u v => (u,v)) (fun _ _ _ _ _ _ _ l h => ⟨l,h⟩)

end RAMLib.Parameters.Cache
