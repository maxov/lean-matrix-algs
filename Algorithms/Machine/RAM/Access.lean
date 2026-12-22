module

public import Algorithms.Machine.Memory.Frame
public import Mathlib.Logic.Relation

/-! Check every primitive operation at the state where it executes. A loop
head is reachable by zero or more successful iterations of Frontier's body.
This includes transient writes, even when a later instruction restores a cell. -/

@[expose] public section
namespace RAMLib
open Cslib.GenericRAM

variable {M : Model} {r : ℕ} {k : M.Config} {p q : Code M r}
    {s t : Data M r} {n : ℕ} {W : Set M.Address}

def AtOps (k : M.Config) (P : Op M r → Data M r → Prop) : Code M r → Data M r → Prop
  | .skip, _ => True
  | .op o, s => P o s
  | .seq a b, s => AtOps k P a s ∧ ∀ t n, Exec k a s t n → AtOps k P b t
  | .branch c a b, s => (c.eval k s = some true → AtOps k P a s) ∧
      (c.eval k s = some false → AtOps k P b s)
  | .loop c b, s => ∀ t, Relation.ReflTransGen
      (fun x y => c.eval k x = some true ∧ ∃ n, Exec k b x y n) s t →
      c.eval k t = some true → AtOps k P b t
  | .loopUntil c b, s => ∀ t, Relation.ReflTransGen
      (fun x y => c.eval k x = some false ∧ ∃ n, Exec k b x y n) s t →
      c.eval k t = some false → AtOps k P b t

variable {P : Op M r → Data M r → Prop}

theorem AtOps.of_ops (h : ∀ o ∈ p.ops, ∀ d, P o d) : AtOps k P p s := by
  induction p generalizing s with
  | skip => trivial
  | op o => exact h o (by simp) s
  | seq a b ha hb | branch _ a b ha hb =>
    simp only [Cslib.Program.Code.ops, List.mem_append] at h
    simp only [AtOps]
    constructor
    · intros; exact ha fun o ho => h o (.inl ho)
    · intros; exact hb fun o ho => h o (.inr ho)
  | loop _ b hb | loopUntil _ b hb =>
    simp only [AtOps]
    intros
    exact hb h

theorem AtOps.seq (run : ExecWithin k p s t n) (left : AtOps k P p s)
    (right : AtOps k P q t) : AtOps k P (.seq p q) s := by
  obtain ⟨_,_,e⟩ := run
  rw [AtOps]
  exact ⟨left, fun _ _ g => (e.unique g).1 ▸ right⟩

/-- Use the same body proof as a loop time bound. Only successful iterations
can reach the next test, and the body is absent on the exit path. -/
theorem AtOps.loop {c : Cond M r} {α : Type*} (I : α → Data M r → Prop) {a : α}
    (start : I a s)
    (step : ∀ i d, I i d → c.eval k d = some true →
      AtOps k P p d ∧ ∃ j e b, ExecWithin k p d e b ∧ I j e) :
    AtOps k P (.loop c p) s := by
  rw [AtOps]
  intro t path test
  have inv : ∃ i, I i t := by
    clear test
    induction path with
    | refl => exact ⟨_,start⟩
    | tail _ pair ih =>
      obtain ⟨i,h⟩ := ih
      obtain ⟨guard,_,run⟩ := pair
      obtain ⟨_,j,e,_,⟨_,_,r⟩,next⟩ := step i _ h guard
      exact ⟨j,(r.unique run).1 ▸ next⟩
  obtain ⟨i,h⟩ := inv
  exact (step i t h test).1

def writeAllowed (k : M.Config) (W : Set M.Address) : Op M r → Data M r → Prop
  | .store addr _, d => ∀ a, M.address k (d.regs addr) = some a → a ∈ W
  | _, _ => True

abbrev WritesIn (k : M.Config) (p : Code M r) (s : Data M r) (W : Set M.Address) :=
  AtOps k (writeAllowed k W) p s

def readOnly (p : Code M r) : Bool :=
  p.ops.all fun o => match o with | .store _ _ => false | _ => true

theorem WritesIn.read (h : readOnly p) : WritesIn k p s W := by
  apply AtOps.of_ops
  intro o ho d
  have := List.all_eq_true.mp h o ho
  cases o <;> first | exact True.intro | contradiction

theorem WritesIn.store {addr src : Fin r} {a : M.Address}
    (ha : M.address k (s.regs addr) = some a) (ok : a ∈ W) :
    WritesIn k (.op (.store addr src)) s W := by
  rw [WritesIn,AtOps,writeAllowed]
  exact fun b hb => Option.some.inj (ha.symm.trans hb) ▸ ok

end RAMLib
