module
public import Algorithms.Machine.Algebraic.Journal.Store

/-! A successful source run needs at most two log cells per step.
After rollback the protected prefix is unchanged and the rest of
the virtual address space contains the final source memory. -/
@[expose] public section
namespace RAMLib.Algebraic.Journal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} {w lo hi base n : ℕ} {initial mem other : ℕ → ℕ ⊕ K}
variable [Field K] [DecidableEq K] {less : K → K → Option Bool}
local notation "M" => model K less
variable {s t : Data (model K less) 10}
variable {r v p k cap fuel : ℕ} {x y : Data (model K less) r}
local notation "start" => p+r
local notation "stop" => p+r+2^w

theorem simulation :
    Lowering.Budgeted (@instructionSet M w r) (@instructionSet M v 10)
      compiler (Holds w v p k cap initial) 20 :=
  ⟨fun le h => h.weaken le,fun _ _ _ _ _ e h => h.instruction e,
    fun _ _ _ _ e h => h.guard e,fun _ _ _ _ e h => h.guard e⟩

def program (c : Code M r) := (compiler.compile c).seq restore

structure Result (w p k cap : ℕ) (initial : ℕ → ℕ ⊕ K) (y : Data M r) (u : Data M 10) : Prop where
  slots : ∀ i, u.mem (p+i.val) = y.regs i
  data : ∀ j, k ≤ j → j < 2^w → u.mem (p+r+j) = y.mem j
  restored : ∀ j, j < k → u.mem (p+r+j) = initial (p+r+j)
  keep : ∀ j, j < p ∨ p+r+2^w+2*cap ≤ j → u.mem j = initial j

theorem run (h : Holds w v p k cap initial cap x s) {c : Code M r}
    (exec : ExecWithin w c x y cap) :
    ∃ u, ExecWithin v (program c) s u (28*cap+2) ∧ Result w p k cap initial y u := by
  obtain ⟨n,le,e⟩ := exec
  obtain ⟨t,go,next⟩ := simulation.run (m := 0) e (h.weaken (by omega))
  obtain ⟨j,ptr,budget,fit,log,keep⟩ := next.2.history
  obtain ⟨u,undo,restored,same⟩ := log.restore ptr next.2.one next.2.logBase (by omega) next.2.size
  refine ⟨u,(go.seq undo).mono (by omega),?_,?_,?_,?_⟩
  · intro i
    exact (same _ (by have := i.isLt; omega)).trans (next.1.slots i)
  · intro l lo hi
    exact (same _ (by omega)).trans (next.1.data l hi)
  · intro l hl
    exact restored _ (by omega) (by omega)
  intro l hl
  have := next.2.size
  exact (same _ (by omega)).trans (keep _ (by omega))

end RAMLib.Algebraic.Journal
