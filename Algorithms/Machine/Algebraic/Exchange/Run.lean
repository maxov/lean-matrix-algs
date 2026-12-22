module
public import Algorithms.Machine.Algebraic.Exchange.Step

/-! Run an unchanged routine with two ranges exchanged using one
additional register. This applies to nested calls and loop bodies. -/
@[expose] public section
namespace RAMLib.Algebraic.Exchange
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
local notation "M" => model K less
variable {w r p q k j n : ℕ} {x y : Data (model K less) r} {s t : Data (model K less) (r+1)}
variable {a : Fin r}

theorem Holds.guard (h : Holds p q k x s) {b : Cond M r} {v : Bool}
    (eq : b.eval w x = some v) :
    ∃ t, ExecWithin w ((compiler p q k).prepare b) s t 23 ∧ Holds p q k x t ∧
      ((compiler p q k).test b).eval w t = some v := by
  refine ⟨s,⟨0,by decide,.skip⟩,h,?_⟩
  cases b with
  | test op args =>
    have same : s.regs ∘ (low r ∘ args) = x.regs ∘ args := funext fun i => h.regs (args i)
    simpa only [compiler,Registers.test,Cond.eval,same] using eq

theorem simulation (sep : p+k ≤ q) (room : q+k < 2^w) :
    Lowering.Simulates (@instructionSet M w r) (@instructionSet M w (r+1))
      (compiler p q k) (Holds p q k) 23 :=
  ⟨fun _ _ _ _ e h => h.instruction sep room e,
    fun _ _ _ e h => h.guard e,fun _ _ _ e h => h.guard e⟩

theorem run (sep : p+k ≤ q) (room : q+k < 2^w) (h : Holds p q k x s)
    {c : Code M r} (exec : ExecWithin w c x y n) :
    ∃ t, ExecWithin w ((compiler p q k).compile c) s t (24*n) ∧ Holds p q k y t := by
  obtain ⟨_,le,e⟩ := exec
  obtain ⟨t,go,out⟩ := (simulation sep room).run e h
  exact ⟨t,go.mono (Nat.mul_le_mul_left _ le),out⟩

end RAMLib.Algebraic.Exchange
