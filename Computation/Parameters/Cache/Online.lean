module
public import Computation.Parameters.Cache.Compile
public import Computation.Parameters.Online

/-!
# Online programs with additive compilation cost

An initializer precedes the program and pays for all nonconstant
expressions. No preparation is needed at the start of a loop iteration.
-/
@[expose] public section
noncomputable section
namespace RAMLib.Parameters
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic Registers Online
variable {α : Type} {p r q : ℕ} {E : Context α p} {a b : α → Flat.Block r}

namespace Cache

structure Prepared (E : Context α p) (x : α) (le : r ≤ q) (s : Source)
    (init : CPU q) (T : ℕ) (P : State q → Prop) : Prop where
  stable : Stable r P
  loaded : ∀ y, P y → Loaded E x r y
  start : ∀ u y, Linked E x le u y →
    ∃ z, ExecWithin s.width init y z T ∧ Match le P u z

theorem Plan.allocate {β : ℕ → Type} {A : Target α r β} (h : Plan E A) :
    ∃ n k : ℕ, ∀ q, ∀ room : r+p+n+k < q, ∃ (init : CPU q) (code : β q),
      ∀ x (s : Source), width (E.size x) k ≤ s.width →
      ∃ P, Prepared E x (by omega : r ≤ q) s init (n*time (E.size x) k) P ∧
        A (by omega) x s P code := by
  obtain ⟨n,k,h⟩ := h
  refine ⟨n,k,fun q room => ?_⟩
  obtain ⟨init,code,ok⟩ := h q (r+p) le_rfl room
  refine ⟨init,code,fun x s wide => ?_⟩
  obtain ⟨P,loc,run,valid⟩ := ok x s wide
  let R (z : State q) := Loaded E x r z ∧ P z
  have safe : Stable r R := by
    intro y z h keep
    exact ⟨fun i j e => (keep j (by omega)).trans (h.1 i j e),
      loc.stable (Nat.le_add_right ..) h.2 keep⟩
  refine ⟨R,⟨safe,fun _ h => h.1,?_⟩,valid R safe fun _ h => h.2⟩
  intro u y rel
  obtain ⟨z,ex,saved,pin⟩ := run y rel.args
  have after := rel.keep saved
  exact ⟨z,ex,after.data,after.args,pin⟩

/-- Absorb the constant literal count into the common polylog bound. -/
theorem Plan.finish {β : ℕ → Type} {A : Target α r β} (h : Plan E A) :
    ∃ k, ∀ q, ∀ room : r+p+k < q, ∃ (init : CPU q) (code : β q),
      ∀ x (s : Source), width (E.size x) k ≤ s.width →
      ∃ P, Prepared E x (by omega : r ≤ q) s init (time (E.size x) k) P ∧
        A (by omega) x s P code := by
  obtain ⟨n,k,h⟩ := h.allocate
  refine ⟨n+k,fun q room => ?_⟩
  obtain ⟨init,c,ok⟩ := h q (by omega)
  refine ⟨init,c,fun x s wide => ?_⟩
  obtain ⟨P,prep,run⟩ := ok x s ((width_mono (Nat.le_add_left ..)).trans wide)
  refine ⟨P,⟨prep.stable,prep.loaded,?_⟩,run⟩
  intro u y rel
  obtain ⟨z,ex,after⟩ := prep.start u y rel
  exact ⟨z,ex.mono ((Nat.mul_le_mul_right _ (const_le_time le_rfl)).trans (time_mul le_rfl)),after⟩

theorem Prepared.sim {x : α} {le : r ≤ q} {s : Source} {init : CPU q}
    {T : ℕ} {P : State q → Prop} {a : Flat.Block r} {c : Flat.Block q}
    (prep : Prepared E x le s init T P) (run : Flat.Sim s (Match le P) a c 1 0) :
    Flat.Sim s (Linked E x le) a (.seq (.cpu init) c) 1 T := by
  intro p z i j src dst H K B pos ok tail u y rel
  obtain ⟨v,⟨n,le,go⟩,out⟩ := prep.start u y rel
  rw [Flat.Block.size,← Nat.add_assoc] at tail
  apply Flat.Covers.delay (dst.left.cpu go) (by omega : n+(B+0) ≤ B+T)
  apply run src dst.right pos ok _ u v out
  exact fun l t h => tail l t ⟨h.data,prep.loaded _ h.bank⟩

def block (a : α → Flat.Block r) : Target α r Flat.Block :=
  fun le x s P c => Flat.Sim s (Match le P) (a x) c 1 0

theorem loop {s : Source} {f : Cond real r} {g : Cond real q}
    {a : Flat.Block r} {c : Flat.Block q} {R : State r → State q → Prop}
    (tests : Flat.Tests s R f g) (body : Flat.Sim s R a c 1 0) :
    Flat.Sim s R (.loop f a) (.loop g c) 1 0 := by
  intro p z i j src dst H K B pos ok tail
  exact src.cycle.compare dst.cycle tests body ok pos tail

end Cache

def Cached (E : Context α p) (a : α → Flat.Block r) := Cache.Plan E (Cache.block a)

namespace Cached
open Cache

theorem cpu {c : α → CPU r} (h : Template E c) : Cached E (fun x => .cpu (c x)) :=
  h.cache.map (fun _ u => .cpu u) (fun _ _ _ _ _ _ run => Flat.Refinement.online run)

theorem draw (i : Fin r) : Cached E (fun _ => .draw i) :=
  Plan.pure (fun le => .draw (initial le i))
    (fun _ _ _ _ safe => Flat.Sim.draw (fun _ _ h n => h.set safe i (.inl n)))

theorem seq (l : Cached E a) (h : Cached E b) :
    Cached E (fun x => .seq (a x) (b x)) :=
  Plan.combine l h (fun _ u v => .seq u v)
    (fun _ _ _ _ _ _ _ left right => Flat.Sim.seq left right)

theorem branch (t : Cond real r) (l : Cached E a) (h : Cached E b) :
    Cached E (fun x => .branch t (a x) (b x)) :=
  Plan.combine l h (fun le u v => .branch (test (initial le) t) u v)
    (fun le _ s R _ _ _ left right => Flat.Sim.branch (Match.tests le R s t) left right)

theorem loop (t : Cond real r) (h : Cached E a) : Cached E (fun x => .loop t (a x)) :=
  Plan.map h (fun le u => .loop (test (initial le) t) u)
    (fun le _ s R _ _ body => Cache.loop (Match.tests le R s t) body)

theorem fixed (c : Flat.Block r) : Cached E (fun _ => c) := by
  induction c with
  | cpu c => exact .cpu (.fixed c)
  | draw i => exact .draw i
  | seq _ _ l h => exact .seq l h
  | branch _ _ _ l h => exact .branch _ l h
  | loop _ _ h => exact .loop _ h

/-- Both the extra registers and the initial evaluation time are
independent of the number of loop iterations. The program size includes
the full initializer and the width check leaves room for the final halt. -/
theorem costed (h : Cached E a) :
    ∃ n k : ℕ, ∃ c : Flat.Block (r+p+n+k+1), ∀ x (s : Source),
      max (width (E.size x) k) (c.size.log2+1) ≤ s.width →
      c.size < 2^s.width ∧ Flat.Sim s (Linked E x (by omega : r ≤ r+p+n+k+1)) (a x) c
        1 (n*time (E.size x) k) := by
  obtain ⟨n,k,alloc⟩ := Plan.allocate h
  obtain ⟨init,c,ok⟩ := alloc (r+p+n+k+1) (Nat.lt_succ_self _)
  refine ⟨n,k,.seq (.cpu init) c,fun x s w => ?_⟩
  obtain ⟨P,prep,run⟩ := ok x s (max_le_iff.mp w).1
  exact ⟨Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (max_le_iff.mp w).2),
    prep.sim run⟩

theorem compile (h : Cached E a) :
    ∃ k, ∀ q, ∀ room : r+p+k < q, ∃ c : Flat.Block q,
      ∀ x (s : Source), width (E.size x) k ≤ s.width →
      Flat.Sim s (Linked E x (by omega : r ≤ q)) (a x) c 1 (time (E.size x) k) := by
  obtain ⟨k,h⟩ := Plan.finish h
  refine ⟨k,fun q room => ?_⟩
  obtain ⟨init,c,ok⟩ := h q room
  refine ⟨.seq (.cpu init) c,fun x s wide => ?_⟩
  obtain ⟨P,prep,run⟩ := ok x s wide
  exact prep.sim run

theorem uniform (h : Cached E a) : Uniform E a := by
  obtain ⟨k,h⟩ := h.compile
  refine ⟨k,fun q room => ?_⟩
  obtain ⟨c,ok⟩ := h q room
  exact ⟨c,fun x s w => (ok x s w).mono one_le_time le_rfl⟩

end Cached
end RAMLib.Parameters
