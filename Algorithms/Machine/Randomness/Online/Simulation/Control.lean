module
public import Algorithms.Machine.Randomness.Online.Simulation.Compare

/-! Branches and loops preserve the comparison. A loop pays for any
setup required by its body from the cost of each successful guard. -/
@[expose] public section
noncomputable section
namespace RAMLib.Online.Flat
open Cslib Cslib.GenericRAM.Algebraic
variable {s : Source} {r q : ℕ} {R : Data r → Data q → Prop}
    {p : Trial r} {z : Trial q} {i j H K B D L N M : ℕ} {a b : Block r} {c d : Block q}
    {x x' : Data r} {y y' : Data q}
    {f : GenericRAM.Cond real r} {g : GenericRAM.Cond real q}

def Tests (s : Source) (R : Data r → Data q → Prop)
    (f : GenericRAM.Cond real r) (g : GenericRAM.Cond real q) :=
  ∀ x y, R x y → g.eval s.width y = f.eval s.width x

theorem Sim.branch (tests : Tests s R f g) (yes : Sim s R a c D L) (no : Sim s R b d D L) :
    Sim s R (.branch f a b) (.branch g c d) D L := by
  intro p z i j src dst H K B pos ok tail x y rel
  have agree := tests x y rel
  cases e : f.eval s.width x with
  | none =>
    have fit := src.fit
    rw [Block.size] at fit
    exact .fault (branch_fault src.code.head (by omega) e)
  | some v =>
    cases v with
    | true =>
      rw [Block.size,Block.size,← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc,
        ← Nat.add_assoc, Nat.add_right_comm _ a.size 2, Nat.add_right_comm _ c.size 2] at tail
      exact .next (src.take e) (dst.take (agree.trans e)) (Nat.le_succ _) (by omega)
        (yes src.yes dst.yes pos ok tail _ _ rel)
    | false =>
      have endNo : Compare s R p z H K B (i+1+b.size) (j+1+d.size) := by
        intro x y h
        exact .next src.past dst.past (Nat.le_succ _) (by omega) (tail x y h)
      exact .next (src.skip e) (dst.skip (agree.trans e)) (Nat.le_succ _) (by omega)
        (no src.no dst.no pos ok endNo _ _ rel)

/-- Both senses of the guard occur in the structured instruction set.
The exit path has one or two instructions depending on the sense. -/
structure Cycle (s : Source) (prog : Program r) (start entry stop : ℕ)
    (f : GenericRAM.Cond real r) (a : Block r) (again : Bool) (ticks : ℕ) : Prop where
  body : Placed s prog entry a
  fault : ∀ {x}, f.eval s.width x = none → step s prog (start,x) = .fault
  enter : ∀ {x}, f.eval s.width x = some again → step s prog (start,x) = .next (entry,x)
  back : ∀ {x}, step s prog (entry+a.size,x) = .next (start,x)
  exit : ∀ {x}, f.eval s.width x = some (!again) → Path s prog (start,x) (stop,x) ticks

theorem Cycle.compare {i' j' u v ticks : ℕ} {again : Bool}
    (src : Cycle s p.code i i' u f a again ticks) (dst : Cycle s z.code j j' v g c again ticks)
    (tests : Tests s R f g) (body : Sim s R a c D L) (ok : D ≤ K) (per : L+1 ≤ K)
    (tail : Compare s R p z H K B u v) : Compare s R p z H K B i j := by
  induction H with
  | zero =>
    intro x y _ t ht n _
    rw [Nat.eq_zero_of_le_zero ht,p.zero]
    apply Trial.le_one
  | succ H ih =>
    intro x y h
    have agree := tests x y h
    cases e : f.eval s.width x with
    | none => exact .fault (src.fault e)
    | some b =>
      by_cases test : b = again
      · subst b
        have start := ih (tail.mono (Nat.le_succ _) le_rfl)
        have last : Compare s R p z H K B (i'+a.size) (j'+c.size) :=
          fun x y rel => .next src.back dst.back (Nat.le_succ _) (by omega) (start x y rel)
        exact .next (src.enter e) (dst.enter (agree.trans e)) le_rfl (by omega)
          (body src.body dst.body (by omega) (by omega) last x y h)
      · have ne : b = !again := by cases b <;> cases again <;> simp_all
        rw [ne] at e
        have le := Nat.le_mul_of_pos_left ticks (show 0 < K by omega)
        exact .paths (src.exit e) (dst.exit (agree.trans e)) (Nat.le_add_right ..) (by omega)
          (tail x y h)

theorem Placed.cycle {prog : Program r} (h : Placed s prog i (.loop f a)) :
    Cycle s prog i (i+2) (i+(Block.loop f a).size) f a true 2 := by
  refine ⟨h.body,?_,fun e => h.enter e,h.back,fun e => h.exit e⟩
  intro x e
  have fit := h.fit
  rw [Block.size] at fit
  exact branch_fault h.code.head (by omega) e

theorem Sim.loop (tests : Tests s R f g) (body : Sim s R a c D L) :
    Sim s R (.loop f a) (.loop g c) (D+L+1) 0 := by
  intro p z i j src dst H K B pos ok tail
  exact src.cycle.compare dst.cycle tests body (by omega) (by omega) tail

end RAMLib.Online.Flat
