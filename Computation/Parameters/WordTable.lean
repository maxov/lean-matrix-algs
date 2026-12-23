module
public import Computation.Parameters.Calls
public import Computation.Parameters.Cache.Online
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
open Cslib GenericRAM.Algebraic RAMLib.Algebraic Registers Online Cache
variable {α : Type} {p r q D : ℕ} {E : Context α p} {x : α} {le : r ≤ q}

variable {P : State q → Prop}

theorem Cache.Match.fixed (le : r ≤ q) (safe : Stable r P) (s : Source) (c : CPU r) :
    Flat.Refinement s (Match le P) 1 c (Registers.rename (initial le) c) := by
  induction c with
  | skip => exact .skip
  | op o => exact Match.op le safe s o
  | seq _ _ l h => exact .seq l h
  | branch t _ _ l h => exact .branch (Match.tests le P s t) l h
  | loop t _ h => exact .loop (Match.tests le P s t) h
  | loopUntil t _ h => exact .loopUntil (Match.tests le P s t) h

private theorem stable (E : Context α p) (x : α) (r : ℕ) : Stable r (Loaded E x r (r := q)) :=
  fun _ _ loaded keep i j e => (keep j (by omega)).trans (loaded i j e)

private theorem eq (E : Context α p) (x : α) (le : r ≤ q) :
    Linked E x le = Match le (Loaded E x r) := by
  funext a b
  exact propext ⟨fun h => ⟨h.data,h.args⟩,fun h => ⟨h.data,h.bank⟩⟩

theorem Linked.fixed (E : Context α p) (x : α) (le : r ≤ q) (s : Source)
    (c : CPU r) (ok : 1 ≤ D) :
    Flat.Refinement s (Linked E x le) D c (Registers.rename (initial le) c) := by
  rw [eq]
  exact (Match.fixed le (stable E x r) s c).mono ok

namespace Generator

private theorem pair (f : Fin r ↪ Fin q) (i j : Fin r) :
    f ∘ ![i,j] = ![f i,f j] := by
  funext l
  fin_cases l <;> rfl

private theorem guard (le : r ≤ q) (P : State q → Prop) (s : Source) (i j : Fin r) :
    Flat.Tests s (Match le P) (belowLength i j)
      (belowLength (initial le i) (initial le j)) := by
  simpa only [test,belowLength,pair] using Match.tests le P s (belowLength i j)

theorem fill (le : r ≤ q) (safe : Stable r P) (s : Source) (a : Fin 9 ↪ Fin r) :
    Flat.Sim s (Match le P) (WordTable.fill a)
      (WordTable.fill (a.trans (initial le))) 1 0 := by
  have tick : Registers.rename (initial le) (Pack.tick a) = Pack.tick (a.trans (initial le)) := by
    simp only [Registers.rename,Registers.op,Program.Code.map,Pack.tick,pair]
    rfl
  have save : Registers.rename (initial le) (Buffer.save (WordTable.slots a)) =
      Buffer.save (WordTable.slots (a.trans (initial le))) := by
    simp only [Registers.rename,Registers.op,Program.Code.map,Buffer.save,storeAt,pair]
    rfl
  have update := (Match.fixed le safe s (Pack.tick a)).online
  have store := (Match.fixed le safe s (Buffer.save (WordTable.slots a))).online
  rw [tick] at update
  rw [save] at store
  have draw := Flat.Sim.draw (D := 1) (s := s) (R := Match le P) (k := a 5)
    (fun _ _ h n => h.set safe (a 5) (.inl n))
  have sample := (Match.fixed le safe s (Pack.reset a)).online.seq
    (Cache.loop (guard le P s (a 7) (a 8)) (draw.seq update))
  exact Cache.loop (guard le P s (a 0) (a 1)) (sample.seq store)

theorem template {h n b : α → ℕ} (a : Fin 9 ↪ Fin r)
    (base : Word E h) (count : Word E n) (bits : Word E b) :
    Template E (fun x => WordTable.args a (h x) (n x) (b x)) := by
  unfold WordTable.args
  parameter_code

def code (a : Fin 9 ↪ Fin r) (le : r ≤ q) (c : CPU q) : Flat.Block q :=
  .seq (.cpu c) (WordTable.fill (a.trans (initial le)))

variable {a : Fin 9 ↪ Fin r} {c : CPU q} {h n b w pc T : ℕ}

theorem simCached {s : Source} (safe : Stable r P)
    (args : Flat.Refinement s (Match le P) 1 (WordTable.args a h n b) c) :
    Flat.Sim s (Match le P) (WordTable.generate a h n b) (code a le c) 1 0 :=
  args.online.seq (fill le safe s a)

theorem sim {s : Source}
    (args : Flat.Refinement s (Linked E x le) D (WordTable.args a h n b) c)
    (pos : 1 ≤ D) :
    Flat.Sim s (Linked E x le) (WordTable.generate a h n b) (code a le c) D 0 := by
  rw [eq] at args ⊢
  exact args.online.seq ((fill le (stable E x r) s a).mono pos le_rfl)

private theorem limitWith {wide : 2^1 < 2^w} {program : Flat.Program q} {y : State q}
    (bank : Stable r P)
    (args : Flat.Refinement (Source.coin w wide) (Match le P) D (WordTable.args a h n b) c)
    (pos : 1 ≤ D) (room : h+n < 2^w) (fit : 2^b < 2^w)
    (place : Flat.Placed (Source.coin w wide) program pc (code a le c))
    (loaded : P y)
    (done : ∀ z, P z → QueryLimit (Flat.step (Source.coin w wide) program)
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
  apply bank rel.bank
  intro j hj
  have safe (l : Fin 9) : j ≠ (a.trans (initial le)) l := fun bad => by
    have : j.val = (a l).val := congrArg Fin.val bad
    omega
  exact hz.reg j (safe 0) (safe 4) (safe 5) (safe 6) (safe 7)

theorem limitCached {wide : 2^1 < 2^w} {program : Flat.Program q} {y : State q}
    (bank : Stable r P)
    (args : Flat.Refinement (Source.coin w wide) (Match le P) 1 (WordTable.args a h n b) c)
    (room : h+n < 2^w) (fit : 2^b < 2^w)
    (place : Flat.Placed (Source.coin w wide) program pc (code a le c))
    (loaded : P y)
    (done : ∀ z, P z → QueryLimit (Flat.step (Source.coin w wide) program)
      (pc+(code a le c).size,z) T) :
    QueryLimit (Flat.step (Source.coin w wide) program) (pc,y) (b*n+T) := by
  exact limitWith bank args le_rfl room fit place loaded done

theorem limit {wide : 2^1 < 2^w} {program : Flat.Program q} {y : State q}
    (args : Flat.Refinement (Source.coin w wide) (Linked E x le) D (WordTable.args a h n b) c)
    (pos : 1 ≤ D) (room : h+n < 2^w) (fit : 2^b < 2^w)
    (place : Flat.Placed (Source.coin w wide) program pc (code a le c))
    (loaded : Loaded E x r y)
    (done : ∀ z, Loaded E x r z → QueryLimit (Flat.step (Source.coin w wide) program)
      (pc+(code a le c).size,z) T) :
    QueryLimit (Flat.step (Source.coin w wide) program) (pc,y) (b*n+T) := by
  rw [eq] at args
  exact limitWith (stable E x r) args pos room fit place loaded done

end Generator

theorem Cached.generate {h n b : α → ℕ} (a : Fin 9 ↪ Fin r)
    (base : Word E h) (count : Word E n) (bits : Word E b) :
    Cached E (fun x => WordTable.generate a (h x) (n x) (b x)) :=
  (Generator.template a base count bits).cache.map (fun le c => Generator.code a le c)
    (fun _ _ _ _ _ safe run => Generator.simCached safe run)

end RAMLib.Parameters
