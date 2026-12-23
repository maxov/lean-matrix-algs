module
public import Computation.Parameters.Cache.Online

/-!
# Fixed deterministic continuations with additive setup time

A measured parameter bank can be installed after a random prefix. Each
successful execution of the indexed program is then simulated at unit
cost, including all iterations inside the continuation.
-/
@[expose] public section
noncomputable section
namespace RAMLib.Parameters
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic Registers Online
variable {α : Type} {p r q : ℕ} {E : Context α p} {a : α → CPU r}

structure CachedCPU (s : Source) (R : State r → State q → Prop) (setup : ℕ)
    (a : CPU r) (c : CPU q) : Prop where
  within : ∀ {x y z T}, R x y → ExecWithin s.width a x z T →
    ∃ v, ExecWithin s.width c y v (setup+T) ∧ R z v

theorem Template.costed (h : Template E a) :
    ∃ k, ∀ q, ∀ room : r+p+k < q, ∃ c : CPU q,
      ∀ x (s : Source), width (E.size x) k ≤ s.width →
        CachedCPU s (Linked E x (by omega : r ≤ q)) (time (E.size x) k) (a x) c := by
  obtain ⟨k,build⟩ := Cache.Plan.finish h.cache
  refine ⟨k,fun q room => ?_⟩
  obtain ⟨init,c,ok⟩ := build q room
  refine ⟨.seq init c,fun x s wide => ?_⟩
  obtain ⟨P,prep,run⟩ := ok x s wide
  constructor
  intro u y z T linked ex
  obtain ⟨v,start,rel⟩ := prep.start u y linked
  obtain ⟨w,move,out⟩ := Flat.Refinement.within run le_rfl rel ex
  rw [one_mul] at move
  exact ⟨w,start.seq move,out.data,prep.loaded _ out.bank⟩

end RAMLib.Parameters
