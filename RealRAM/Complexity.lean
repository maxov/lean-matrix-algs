import RealRAM.Frames
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Log

namespace RealRAM
open Filter Asymptotics
noncomputable section

abbrev Rep (X : Type) := X → Assertion
def Unambiguous {X : Type} (A : Rep X) : Prop := ∀ x y s, A x s → A y s → x = y

structure Layout (X : Type) where
  holds : Rep X
  total : ∀ x, ∃ s, holds x s
  unique : Unambiguous holds

variable {X Y Z : Type} {ext : Bool}
def Layout.restrict (A : Layout X) (P : X → Prop) : Layout {x // P x} where
  holds x := A.holds x.val
  total x := A.total x.val
  unique _ _ s h k := Subtype.ext (A.unique _ _ s h k)

def GraphOf (f : X → Y) (x : X) (y : Y) := y = f x

def Implements (p : Code ext 0) (A : Layout X) (B : Layout Y)
    (R : X → Y → Prop) (T : X → ℕ) (W : Region) : Prop :=
  ∀ x, Triple p emptyEnv (A.holds x)
    (fun s t => Frame W s t ∧ ∃ y, R x y ∧ B.holds y t) (T x)

structure Algorithm (A : Layout X) (B : Layout Y)
    (R : X → Y → Prop) (T : X → ℕ) (W : Region) (ext : Bool := false) where
  program : Code ext 0
  correct : Implements program A B R T W

def ComputableWithin (A : Layout X) (B : Layout Y)
    (R : X → Y → Prop) (T : X → ℕ) (ext : Bool := false) : Prop :=
  ∃ W, Nonempty (Algorithm A B R T W ext)

def ComputableInO (A : Layout X) (B : Layout Y) (R : X → Y → Prop)
    (L : Filter X) (G : X → ℕ) (ext : Bool := false) : Prop :=
  ∃ T, ComputableWithin A B R T ext ∧ (fun x => (T x : ℝ)) =O[L] (fun x => (G x : ℝ))

variable {A : Layout X} {B : Layout Y} {C : Layout Z} {W V : Region}
  {R : X → Y → Prop} {S : Y → Z → Prop} {T : X → ℕ} {U : Y → ℕ}
  {f : X → Y} {g : Y → Z}

theorem Algorithm.computable (p : Algorithm A B R T W ext) : ComputableWithin A B R T ext :=
  ⟨W, ⟨p⟩⟩

/-- Package a kernel with its statically inferred write region. -/
def Algorithm.ofHoare (p : Code ext 0) (h : ∀ x, Hoare p (A.holds x) (B.holds (f x)) (T x)) :
    Algorithm A B (GraphOf f) T p.writes ext :=
  ⟨p, fun x s hs => ⟨⟨p.frame _ _, f x, rfl, (h x s hs).1⟩, (h x s hs).2⟩⟩

def Algorithm.relComp (q : Algorithm B C S U V ext) (p : Algorithm A B R T W ext)
    (budget : X → ℕ) (bound : ∀ x y, R x y → T x + U y ≤ budget x) :
    Algorithm A C (fun x z => ∃ y, R x y ∧ S y z) budget (Region.union W V) ext where
  program := p.program ;; q.program
  correct := by
    intro x s hs
    obtain ⟨⟨hp, y, hy, hb⟩, tp⟩ := p.correct x s hs
    obtain ⟨⟨hq, z, hz, hc⟩, tq⟩ := q.correct y _ hb
    exact ⟨⟨hp.union hq, z, ⟨y,hy,hz⟩, hc⟩, (Nat.add_le_add tp tq).trans (bound x y hy)⟩

/-- A view change is free only with evidence about the same final cells.
The entry layout and frame allow live data to pass through a call. -/
def Algorithm.view (p : Algorithm A B R T W ext) (C : Layout Z) (H : X → Z → Prop)
    (adapt : ∀ x y s t, A.holds x s → Frame W s t → R x y → B.holds y t →
      ∃ z, H x z ∧ C.holds z t) : Algorithm A C H T W ext where
  program := p.program
  correct := by
    intro x s hs
    obtain ⟨⟨hp, y, hy, hb⟩, tp⟩ := p.correct x s hs
    exact ⟨⟨hp, adapt x y s _ hs hp hy hb⟩, tp⟩

def Algorithm.comp (q : Algorithm B C (GraphOf g) U V ext)
    (p : Algorithm A B (GraphOf f) T W ext) :
    Algorithm A C (GraphOf (g ∘ f)) (fun x => T x + U (f x)) (Region.union W V) ext :=
  (q.relComp p _ (fun _ _ h => by rw [show _ = _ from h])).view _ _
    (by rintro x z s t _ _ ⟨y, rfl, rfl⟩ hz; exact ⟨_, rfl, hz⟩)

def Algorithm.mono (p : Algorithm A B R T W ext) {T' : X → ℕ} (le : ∀ x, T x ≤ T' x) :
    Algorithm A B R T' W ext :=
  ⟨p.program, fun x => (p.correct x).consequence (fun _ => id) (fun _ _ _ => id) (le x)⟩

def Algorithm.iterate {f : X → X} (p : Algorithm A A (GraphOf f) T W ext)
    (count : NatExpr 0 ext) (k c : X → ℕ)
    (read : ∀ x s, A.holds x s → count.read emptyEnv s = k x)
    (bound : ∀ x i, i < k x → T (f^[i] x) ≤ c x) :
    Algorithm A A (GraphOf fun x => f^[k x] x)
      (fun x => count.cost + 1 + k x * (c x + 2)) W ext where
  program := .times count p.program
  correct := by
    intro x
    let I : ℕ → Post := fun i s t => Frame W s t ∧ A.holds (f^[i] x) t
    apply Triple.consequence (Triple.loop_const (body := .block p.program)
      (P := A.holds x) (e := emptyEnv) count (k x) I (c x)
      (fun s hs => ⟨read x s hs, Frame.refl _ _, hs⟩) ?_)
      (fun _ => id) (fun _ _ _ h => ⟨h.1, _, rfl, h.2⟩) le_rfl
    intro i hi s _ t ht
    obtain ⟨⟨fr, y, hy, out⟩, tm⟩ := p.correct (f^[i] x) t ht.2
    change y = _ at hy
    subst y
    exact ⟨⟨ht.1.trans fr, by rw [Function.iterate_succ_apply']; exact out⟩, tm.trans (bound _ _ hi)⟩

def Algorithm.fixed {f : X → X} {c : ℕ} (p : Algorithm A A (GraphOf f) (fun _ => c) W ext)
    (k : ℕ) : Algorithm A A (GraphOf (f^[k])) (fun _ => 2 + k * (c + 2)) W ext :=
  p.iterate (.lit k) (fun _ => k) (fun _ => c) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)

theorem ComputableWithin.comp (q : ComputableWithin B C (GraphOf g) U ext)
    (p : ComputableWithin A B (GraphOf f) T ext) :
    ComputableWithin A C (GraphOf (g ∘ f)) (fun x => T x + U (f x)) ext := by
  obtain ⟨_,⟨p⟩⟩ := p
  obtain ⟨_,⟨q⟩⟩ := q
  exact (q.comp p).computable

theorem ComputableWithin.relComp (q : ComputableWithin B C S U ext)
    (p : ComputableWithin A B R T ext) (budget : X → ℕ)
    (bound : ∀ x y, R x y → T x + U y ≤ budget x) :
    ComputableWithin A C (fun x z => ∃ y, R x y ∧ S y z) budget ext := by
  obtain ⟨_,⟨p⟩⟩ := p
  obtain ⟨_,⟨q⟩⟩ := q
  exact (q.relComp p budget bound).computable

theorem ComputableWithin.iterate {f : X → X} (p : ComputableWithin A A (GraphOf f) T ext)
    (count : NatExpr 0 ext) (k c : X → ℕ)
    (read : ∀ x s, A.holds x s → count.read emptyEnv s = k x)
    (bound : ∀ x i, i < k x → T (f^[i] x) ≤ c x) :
    ComputableWithin A A (GraphOf fun x => f^[k x] x)
      (fun x => count.cost + 1 + k x * (c x + 2)) ext := by
  obtain ⟨_,⟨p⟩⟩ := p
  exact (p.iterate count k c read bound).computable

theorem ComputableWithin.fixed {f : X → X} {c : ℕ}
    (p : ComputableWithin A A (GraphOf f) (fun _ => c) ext) (k : ℕ) :
    ComputableWithin A A (GraphOf (f^[k])) (fun _ => 2 + k * (c + 2)) ext := by
  obtain ⟨_,⟨p⟩⟩ := p
  exact (p.fixed k).computable

/-- The guard is executable syntax. The budget charges the selected arm. -/
def Algorithm.branch {g : X → Y} {U : X → ℕ}
    (yes : Algorithm A B (GraphOf f) T W ext) (no : Algorithm A B (GraphOf g) U V ext)
    (test : Test 0 ext) (cond : X → Bool)
    (guard : ∀ x s, A.holds x s → test.read emptyEnv s = cond x) :
    Algorithm A B (GraphOf fun x => if cond x then f x else g x)
      (fun x => test.cost + 1 + if cond x then T x else U x) (Region.union W V) ext where
  program := .branch test yes.program no.program
  correct := by
    intro x s hs
    cases h : cond x
    · obtain ⟨⟨fr,_,rfl,out⟩,tm⟩ := no.correct x s hs
      simp only [run, Test.eval, guard x s hs, h, Bool.false_eq_true, ite_false,
        GraphOf, Usage.append, add_le_add_iff_left]
      exact ⟨⟨fr.mono (fun _ => Or.inr), _, rfl, out⟩, tm⟩
    · obtain ⟨⟨fr,_,rfl,out⟩,tm⟩ := yes.correct x s hs
      simp only [run, Test.eval, guard x s hs, h, ite_true, GraphOf, Usage.append, add_le_add_iff_left]
      exact ⟨⟨fr.mono (fun _ => Or.inl), _, rfl, out⟩, tm⟩

theorem ComputableWithin.branch {g : X → Y} {U : X → ℕ}
    (yes : ComputableWithin A B (GraphOf f) T ext) (no : ComputableWithin A B (GraphOf g) U ext)
    (test : Test 0 ext) (cond : X → Bool)
    (guard : ∀ x s, A.holds x s → test.read emptyEnv s = cond x) :
    ComputableWithin A B (GraphOf fun x => if cond x then f x else g x)
      (fun x => test.cost + 1 + if cond x then T x else U x) ext := by
  obtain ⟨_,⟨p⟩⟩ := yes
  obtain ⟨_,⟨q⟩⟩ := no
  exact (p.branch q test cond guard).computable

/-- Keep the region in the hypothesis until the live-input proof is discharged. -/
theorem ComputableWithin.view (p : Nonempty (Algorithm A B R T W ext))
    (C : Layout Z) (H : X → Z → Prop)
    (adapt : ∀ x y s t, A.holds x s → Frame W s t → R x y → B.holds y t →
      ∃ z, H x z ∧ C.holds z t) : ComputableWithin A C H T ext := by
  obtain ⟨p⟩ := p
  exact (p.view C H adapt).computable

theorem bigO_of_le {G : X → ℕ} (L : Filter X) (c : ℕ) (h : ∀ x, T x ≤ c * G x) :
    (fun x => (T x : ℝ)) =O[L] (fun x => (G x : ℝ)) := by
  apply IsBigO.of_bound (c : ℝ)
  filter_upwards with x
  simp only [Real.norm_natCast]
  exact_mod_cast h x

theorem ComputableWithin.bigO (h : ComputableWithin A B R T ext) (L : Filter X)
    (G : X → ℕ) (c : ℕ) (bound : ∀ x, T x ≤ c * G x) : ComputableInO A B R L G ext :=
  ⟨T, h, bigO_of_le L c bound⟩

def ComputableInSoftO (A : Layout X) (B : Layout Y) (R : X → Y → Prop) (L : Filter X)
    (G size : X → ℕ) (ext : Bool := false) : Prop :=
  ∃ d : ℕ, ComputableInO A B R L (fun x => G x * (1 + Nat.log 2 (size x + 1)) ^ d) ext

theorem ComputableInO.soft {L : Filter X} (h : ComputableInO A B R L T ext) (size : X → ℕ) :
    ComputableInSoftO A B R L T size ext := ⟨0, by simpa using h⟩

end
end RealRAM
