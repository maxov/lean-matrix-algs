module
public import Algorithms.Machine.Algebraic.Journal.Run

/-! Invoke a routine on ten selected registers with a reusable prefix.
No memory scan is required before the next invocation. -/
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

variable {m : ℕ} (f : Fin 10 ↪ Fin m) {d : Data (model K less) m}

def call (c : Code M r) := Registers.rename f (program c)

theorem call_size (c : Code M r) : (call f c).size ≤ 21*c.size+8 := by
  rw [call,Registers.size,program,Cslib.Program.Code.size]
  exact Nat.add_le_add (size c) (of_decide_eq_true rfl)

theorem invoke {c : Code M r} (room : p+r+2^w+2*cap < 2^v) (len : k ≤ 2^w)
    (regs : d.regs (f 0) = .inl p) (mem : d.regs (f 1) = .inl (p+r))
    (ptr : d.regs (f 6) = .inl (p+r+2^w)) (one : d.regs (f 7) = .inl 1)
    (base : d.regs (f 8) = .inl (p+r+2^w)) (count : d.regs (f 9) = .inl k)
    (valid : ∀ i, i < k → admissible v (d.mem (p+r+i)) = true)
    (exec : ExecWithin w c (Spill.state r p d.mem) y cap) :
    ∃ u, ExecWithin v (call f c) d u (28*cap+2) ∧
      Result w p k cap d.mem y (Registers.view f u) ∧
      ∀ i, (∀ j, f j ≠ i) → u.regs i = d.regs i := by
  have h : Holds w v p k cap d.mem cap (Spill.state r p d.mem) (Registers.view f d) := by
    refine ⟨⟨by omega,regs,mem,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩,one,base,count,
      by omega,?_,0,ptr,by omega,room,fun _ _ _ => rfl,fun _ _ => rfl⟩
    intro l lo hi
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
    exact valid i (by omega)
  exact Registers.call f (run h exec)

end RAMLib.Algebraic.Journal
