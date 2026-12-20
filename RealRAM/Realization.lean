import RealRAM.OperatorService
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

end
end RealRAM
