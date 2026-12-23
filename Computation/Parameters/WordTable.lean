module
public import Computation.Parameters.Calls
public import Computation.Random.Online.WordLimit
import Mathlib.Tactic.FinCases

/-!
# Preserving the number of random queries through parameter compilation

Compile the deterministic arguments of the word generator. The two
sampling loops only need a renaming of the original register bank. This
gives both a simulation and a query bound for every clock, including
clocks that expire before the sampler returns.
-/
@[expose] public section
noncomputable section
namespace RAMLib.Parameters
open Cslib GenericRAM.Algebraic RAMLib.Algebraic Registers Online
variable {α : Type} {p r q D : ℕ} {E : Context α p} {x : α} {le : r ≤ q}

theorem Linked.fixed (E : Context α p) (x : α) (le : r ≤ q) (s : Source)
    (c : CPU r) (ok : 1 ≤ D) :
    Flat.Refinement s (Linked E x le) D c (Registers.rename (initial le) c) := by
  induction c with
  | skip => exact .skip
  | op o => exact Linked.op E x le s o ok
  | seq _ _ l h => exact .seq l h
  | branch t _ _ l h => exact .branch (Linked.tests E x le s t) l h
  | loop t _ h => exact .loop (Linked.tests E x le s t) h
  | loopUntil t _ h => exact .loopUntil (Linked.tests E x le s t) h

namespace Generator

private theorem pair (f : Fin r ↪ Fin q) (i j : Fin r) :
    f ∘ ![i,j] = ![f i,f j] := by
  funext l
  fin_cases l <;> rfl

private theorem loop {s : Source} {f : GenericRAM.Cond real r} {g : GenericRAM.Cond real q}
    {a : Flat.Block r} {c : Flat.Block q} {R : State r → State q → Prop}
    (tests : Flat.Tests s R f g) (body : Flat.Sim s R a c D 0) :
    Flat.Sim s R (.loop f a) (.loop g c) D 0 := by
  intro p z i j src dst H K B pos ok tail
  exact src.cycle.compare dst.cycle tests body ok pos tail

private theorem guard (E : Context α p) (x : α) (le : r ≤ q) (s : Source) (i j : Fin r) :
    Flat.Tests s (Linked E x le) (belowLength i j)
      (belowLength (initial le i) (initial le j)) := by
  simpa only [test,belowLength,pair] using Linked.tests E x le s (belowLength i j)

theorem fill (E : Context α p) (x : α) (le : r ≤ q) (s : Source)
    (a : Fin 9 ↪ Fin r) (ok : 1 ≤ D) :
    Flat.Sim s (Linked E x le) (WordTable.fill a)
      (WordTable.fill (a.trans (initial le))) D 0 := by
  have tick : Registers.rename (initial le) (Pack.tick a) = Pack.tick (a.trans (initial le)) := by
    simp only [Registers.rename,Registers.op,Program.Code.map,Pack.tick,pair]
    rfl
  have save : Registers.rename (initial le) (Buffer.save (WordTable.slots a)) =
      Buffer.save (WordTable.slots (a.trans (initial le))) := by
    simp only [Registers.rename,Registers.op,Program.Code.map,Buffer.save,storeAt,pair]
    rfl
  have update := (Linked.fixed E x le s (Pack.tick a) ok).online
  have store := (Linked.fixed E x le s (Buffer.save (WordTable.slots a)) ok).online
  rw [tick] at update
  rw [save] at store
  have draw := Flat.Sim.draw (D := D) (s := s) (R := Linked E x le) (k := a 5)
    (fun _ _ h n => h.set (a 5) (.inl n))
  have sample := (Linked.fixed E x le s (Pack.reset a) ok).online.seq
    (loop (guard E x le s (a 7) (a 8)) (draw.seq update))
  exact loop (guard E x le s (a 0) (a 1)) (sample.seq store)

theorem template {h n b : α → ℕ} (a : Fin 9 ↪ Fin r)
    (base : Word E h) (count : Word E n) (bits : Word E b) :
    Template E (fun x => WordTable.args a (h x) (n x) (b x)) := by
  unfold WordTable.args
  parameter_code

def code (a : Fin 9 ↪ Fin r) (le : r ≤ q) (c : CPU q) : Flat.Block q :=
  .seq (.cpu c) (WordTable.fill (a.trans (initial le)))

variable {a : Fin 9 ↪ Fin r} {c : CPU q} {h n b w pc T : ℕ}

theorem sim {s : Source}
    (args : Flat.Refinement s (Linked E x le) D (WordTable.args a h n b) c)
    (pos : 1 ≤ D) :
    Flat.Sim s (Linked E x le) (WordTable.generate a h n b) (code a le c) D 0 :=
  args.online.seq (fill E x le s a pos)

theorem limit {wide : 2^1 < 2^w} {program : Flat.Program q} {y : State q}
    (args : Flat.Refinement (Source.coin w wide) (Linked E x le) D (WordTable.args a h n b) c)
    (pos : 1 ≤ D) (room : h+n < 2^w) (fit : 2^b < 2^w)
    (place : Flat.Placed (Source.coin w wide) program pc (code a le c))
    (loaded : Loaded E x r y)
    (done : ∀ z, Loaded E x r z → QueryLimit (Flat.step (Source.coin w wide) program)
      (pc+(code a le c).size,z) T) :
    QueryLimit (Flat.step (Source.coin w wide) program) (pc,y) (b*n+T) := by
  obtain ⟨u,go,input,_⟩ := WordTable.args_spec (x := Registers.view (initial le) y)
    (a := a) wide room fit
  obtain ⟨v,⟨t,_,run⟩,rel⟩ := args.exec pos ⟨rfl,loaded⟩ go
  rw [← rel.data] at input
  have init : WordTable.Input w (a.trans (initial le)) h n b v :=
    ⟨room,fit,input.idx,input.len,input.base,input.one,input.bits⟩
  refine QueryLimit.chain (place.left.cpu run) (WordTable.fill_limit init place.right ?_)
  intro t z hz
  rw [Nat.add_assoc]
  apply done z
  intro i j e
  have safe (l : Fin 9) : j ≠ (a.trans (initial le)) l := fun bad => by
    have : j.val = (a l).val := congrArg Fin.val bad
    omega
  exact (hz.reg j (safe 0) (safe 4) (safe 5) (safe 6) (safe 7)).trans (rel.args i j e)

end Generator
end RAMLib.Parameters
