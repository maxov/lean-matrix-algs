module
public import Computation.Parameters.WordTable

/-!
# Additive bit budgets for cached programs

The budget is valid at every clock. Each block supplies the invariant
needed to count draws in its continuation, even outside the success event.
-/
@[expose] public section
noncomputable section
namespace RAMLib.Parameters
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic Registers Online
variable {α : Type} {p r q : ℕ} {E : Context α p} {a b : α → Flat.Block r}
  {R : α → ℕ → Prop} {N M : α → ℕ}

namespace Cache

def Budget (s : Source) (P : State q → Prop) (c : Flat.Block q) (n : ℕ) :=
  ∀ {pc T} {prog : Flat.Program q} {y}, Flat.Placed s prog pc c → P y →
    (∀ z, P z → QueryLimit (Flat.step s prog) (pc+c.size,z) T) →
    QueryLimit (Flat.step s prog) (pc,y) (n+T)

def meter (R : α → ℕ → Prop) (a : α → Flat.Block r) (N : α → ℕ) :
    Target α r Flat.Block :=
  fun le x s P c => block a le x s P c ∧
    ∀ (w : ℕ) (two : 2^1 < 2^w), s = Source.coin w two → R x w → Budget s P c (N x)

end Cache
open Cache

def Metered (E : Context α p) (R : α → ℕ → Prop) (a : α → Flat.Block r)
    (N : α → ℕ) := Plan E (meter R a N)

namespace Metered

theorem cpu {c : α → CPU r} (h : Template E c) :
    Metered E R (fun x => .cpu (c x)) (fun _ => 0) := by
  refine h.guarded.map (fun _ u => .cpu u) ?_
  intro _ _ _ _ _ _ _ run
  refine ⟨Flat.Refinement.online run.1,?_⟩
  intro w wide eq ready pc T prog y place start done
  rw [Nat.zero_add]
  exact run.2.queryLimit place start done

theorem generate {h n b : α → ℕ} (a : Fin 9 ↪ Fin r)
    (base : Word E h) (count : Word E n) (bits : Word E b)
    (fit : ∀ x w, R x w → h x + n x < 2^w ∧ 2^b x < 2^w) :
    Metered E R (fun x => WordTable.generate a (h x) (n x) (b x))
      (fun x => b x * n x) := by
  refine (Generator.template a base count bits).cache.map
    (fun le c => Generator.code a le c) ?_
  intro _ _ x s _ _ safe run
  refine ⟨Generator.simCached safe run,?_⟩
  intro w wide eq ready
  subst s
  exact Generator.limitCached safe run (fit x w ready).1 (fit x w ready).2

theorem seq (l : Metered E R a N) (h : Metered E R b M) :
    Metered E R (fun x => .seq (a x) (b x)) (fun x => N x + M x) := by
  refine Plan.combine l h (fun _ u v => .seq u v) ?_
  intro _ _ _ _ _ _ _ _ left right
  refine ⟨Flat.Sim.seq left.1 right.1,?_⟩
  intro w wide eq ready pc T prog y place start done
  rw [Nat.add_assoc]
  apply left.2 w wide eq ready place.left start
  intro z hz
  apply right.2 w wide eq ready place.right hz
  rw [Flat.Block.size, ← Nat.add_assoc] at done
  exact done

theorem congr (h : Metered E R a N) (eq : ∀ x, N x = M x) : Metered E R a M :=
  (funext eq : N = M) ▸ h

private theorem finished (a : Flat.Block r) (out : Fin r) :
    Flat.Quiet (a.program out) a.size := by
  intro j le item get
  unfold Flat.Block.program at get
  rw [List.getElem?_append_right (by simpa using le)] at get
  exact ⟨_,List.mem_singleton.mp (List.mem_of_getElem? get),trivial⟩

/-- Any deterministic loader may supply the parameters. The bit count
includes both initialization stages, the compiled body and its halt. -/
def Requests (E : Context α p) (x : α) (le : r ≤ q) (s : Source) (c : Flat.Block q)
    (B : ℕ) :=
  ∀ (out : Fin q) {init : CPU q} {t : ℕ} {u y},
    (∃ v, Exec s.width init y v t ∧ Linked E x le u v) →
    (Flat.Block.seq (.cpu init) c).size < 2^s.width →
    QueryLimit (Flat.step s ((Flat.Block.seq (.cpu init) c).program out)) (0,y) B

theorem compile (h : Metered E R a N) :
    ∃ n k : ℕ, ∀ q, ∀ room : r+p+n+k < q, ∃ c : Flat.Block q,
      ∀ x (s : Source), width (E.size x) k ≤ s.width →
        Flat.Sim s (Linked E x (by omega : r ≤ q)) (a x) c 1 (n*time (E.size x) k) ∧
        (∀ (w : ℕ) (two : 2^1 < 2^w), s = Source.coin w two → R x w →
          Requests E x (by omega : r ≤ q) s c (N x)) := by
  obtain ⟨n,k,build⟩ := Plan.allocate h
  refine ⟨n,k,fun q room => ?_⟩
  obtain ⟨init,c,ok⟩ := build q room
  refine ⟨.seq (.cpu init) c,fun x s wide => ?_⟩
  obtain ⟨P,prep,run⟩ := ok x s wide
  refine ⟨prep.sim run.1,?_⟩
  intro w two eq valid out loader t u y ready pc
  obtain ⟨v,go,rel⟩ := ready
  obtain ⟨z,⟨_,_,ex⟩,after⟩ := prep.start u v rel
  have place := Flat.Placed.top (s := s) (.seq (.cpu loader) (.seq (.cpu init) c)) out pc
  refine QueryLimit.chain (place.left.cpu go) (QueryLimit.chain (place.right.left.cpu ex) ?_)
  rw [← Nat.add_zero (N x)]
  apply run.2 w two eq valid place.right.right after.bank
  intro f _
  apply (finished _ _).queryLimit
  simp [Flat.Block.size,Nat.add_assoc]

/-- A deterministic test can eliminate the entire sampling budget
when the input dimensions select the bypass. -/
theorem gated {fromArgs : α → CPU r} (t : Cond real r) (go : α → Bool)
    (init : Template E fromArgs)
    (testOK : ∀ x w, R x w → ∀ u, ∃ v n,
      Exec w (fromArgs x) u v n ∧ t.eval w v = some (go x))
    (body : Metered E R a N) :
    Metered E R (fun x => .seq (.cpu (fromArgs x)) (.branch t (a x) (.cpu .skip)))
      (fun x => if go x then N x else 0) := by
  refine Plan.combine init.cache body
    (fun le u v => .seq (.cpu u) (.branch (test (initial le) t) v (.cpu .skip))) ?_
  intro q le x s P u v safe pre run
  have tests := Match.tests le P s t
  refine ⟨Flat.Sim.seq (Flat.Refinement.online pre)
    (.branch tests run.1 .skip),?_⟩
  intro w wide eq ready pc T prog y place start done
  subst s
  obtain ⟨z,n,ex,yes⟩ := testOK x w ready (view (initial le) y)
  obtain ⟨j,⟨_,_,move⟩,rel⟩ := Flat.Refinement.exec pre le_rfl ⟨rfl,start⟩ ex
  have flag := (tests _ _ rel).trans yes
  apply QueryLimit.chain (place.left.cpu move)
  cases e : go x with
  | true =>
    simp only [e,↓reduceIte]
    rw [e] at flag
    refine QueryLimit.next (place.right.take flag)
      (run.2 w wide rfl ready place.right.yes rel.bank ?_)
    intro k hk
    simpa only [Flat.Block.size,← Nat.add_assoc,Nat.add_right_comm _ 2] using done k hk
  | false =>
    rw [e] at flag
    simp only [e,Bool.false_eq_true,↓reduceIte,Nat.zero_add]
    exact QueryLimit.next (place.right.skip flag)
      (QueryLimit.next place.right.past (by
        simpa only [Flat.Block.size,Nat.add_assoc] using done j rel.bank))

end Metered
end RAMLib.Parameters
