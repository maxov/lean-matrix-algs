import RealRAM.OperatorService
import RealRAM.Automation
import RealRAM.VectorAdd

namespace RealRAM
noncomputable section
open Finset

structure Realization {X Y : Type} (A : Layout X) (B : Layout Y)
    (R : X → Y → Prop) (ext : Bool := false) where
  time : X → ℕ
  writes : Region
  impl : Algorithm A B R time writes ext

variable {X Y Z : Type} {A : Layout X} {B : Layout Y} {C : Layout Z} {ext : Bool}
  {f : X → Y} {g : Y → Z} {R : X → Y → Prop} {T : X → ℕ} {W : Region}

def Algorithm.realize (p : Algorithm A B R T W ext) : Realization A B R ext := ⟨_,_,p⟩

namespace Realization

theorem within (p : Realization A B R ext) (h : ∀ x, p.time x ≤ T x) :
    ComputableWithin A B R T ext := (p.impl.mono h).computable

def comp (q : Realization B C (GraphOf g) ext) (p : Realization A B (GraphOf f) ext) :=
  (q.impl.comp p.impl).realize

/-- Expose the actual trajectory before applying any uniform envelope. -/
def iterate {f : X → X} (p : Realization A A (GraphOf f) ext)
    (count : NatExpr 0 ext) (k : X → ℕ)
    (read : ∀ x s, A.holds x s → count.read emptyEnv s = k x) :
    Realization A A (GraphOf fun x => f^[k x] x) ext where
  time x := count.cost + 1 + ∑ i ∈ range (k x), (p.time (f^[i] x) + 2)
  writes := p.writes
  impl := {
    program := .times count p.impl.program
    correct := by
      intro x
      let I : ℕ → Post := fun i s t => Frame p.writes s t ∧ A.holds (f^[i] x) t
      apply Triple.consequence (Triple.loop (body := .block p.impl.program)
        (P := A.holds x) (e := emptyEnv) count (k x) I (fun i => p.time (f^[i] x))
        (fun s hs => ⟨read x s hs, Frame.refl _ _, hs⟩) ?_)
        (fun _ => id) (fun _ _ _ h => ⟨h.1, _, rfl, h.2⟩) le_rfl
      intro i _ s _ t ht
      obtain ⟨⟨fr,_,rfl,out⟩,tm⟩ := p.impl.correct (f^[i] x) t ht.2
      exact ⟨⟨ht.1.trans fr,by rw [Function.iterate_succ_apply']; exact out⟩,tm⟩ }

theorem iterateWithin {f : X → X} (p : Realization A A (GraphOf f) ext)
    (count : NatExpr 0 ext) (k : X → ℕ)
    (read : ∀ x s, A.holds x s → count.read emptyEnv s = k x) :
    ComputableWithin A A (GraphOf fun x => f^[k x] x)
      (fun x => count.cost + 1 + ∑ i ∈ range (k x), (p.time (f^[i] x) + 2)) ext :=
  (p.iterate count k read).impl.computable

end Realization

/-- Typed, linked bindings. Layout indices check the shapes and locations
of all live values at an edge. Only the erased program runs. -/
inductive Plan (ext : Bool) :
    {X Y : Type} → Layout X → Layout Y → (X → Y) → Type 1 where
  | call {X Y} {A : Layout X} {B : Layout Y} {f : X → Y}
      (p : Realization A B (GraphOf f) ext) : Plan ext A B f
  | view {X Y} {A : Layout X} {B : Layout Y} {f : X → Y}
      (same : ∀ x s, A.holds x s → B.holds (f x) s) : Plan ext A B f
  | bind {X Y Z} {A : Layout X} {B : Layout Y} {C : Layout Z} {f : X → Y} {g : Y → Z}
      (p : Plan ext A B f) (q : Plan ext B C g) : Plan ext A C (g ∘ f)
  | branch {X Y} {A : Layout X} {B : Layout Y} {f g : X → Y}
      (test : Test 0 ext) (cond : X → Bool)
      (read : ∀ x s, A.holds x s → test.read emptyEnv s = cond x)
      (yes : Plan ext A B f) (no : Plan ext A B g) :
      Plan ext A B (fun x => if cond x then f x else g x)
  | loop {X} {A : Layout X} {f : X → X}
      (count : NatExpr 0 ext) (k : X → ℕ)
      (read : ∀ x s, A.holds x s → count.read emptyEnv s = k x)
      (body : Plan ext A A f) : Plan ext A A (fun x => f^[k x] x)

def Plan.lower : {X Y : Type} → {A : Layout X} → {B : Layout Y} → {f : X → Y} →
    Plan ext A B f → Realization A B (GraphOf f) ext
  | _,_,_,_,_,.call p => p
  | _,_,_,_,_,.view same =>
    (Algorithm.ofHoare (T := fun _ => 0) .skip (fun x s h => ⟨same x s h,le_rfl⟩)).realize
  | _,_,_,_,_,.bind p q => q.lower.comp p.lower
  | _,_,_,_,_,.branch t c h p q => (p.lower.impl.branch q.lower.impl t c h).realize
  | _,_,_,_,_,.loop n k h p => p.lower.iterate n k h

theorem Plan.computable (p : Plan ext A B f) :
    ComputableWithin A B (GraphOf f) p.lower.time ext := p.lower.impl.computable

end
end RealRAM
