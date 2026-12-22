module
public import Algorithms.Machine.Algebraic.Spill.Run
public import Algorithms.Machine.RAM.Registers

/-! Call a larger routine through six selected registers. Its initial
state is read directly from the caller's memory, so unused slots need
no initialization. -/
@[expose] public section
namespace RAMLib.Algebraic.Spill
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic Registers
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
local notation "M" => model K less
variable {r w v p : ℕ} {x y : Data (model K less) r} {s t : Data (model K less) 6} {frame : ℕ → ℕ ⊕ K}

variable {m n : ℕ} (f : Fin 6 ↪ Fin m) {d : Data (model K less) m}

def state (r p : ℕ) (mem : ℕ → ℕ ⊕ K) : Data M r :=
  ⟨fun i => mem (p+i.val),fun j => mem (p+r+j)⟩

def call (c : Code M r) := rename f (compiler.compile c)

theorem call_size (c : Code M r) : (call f c).size ≤ 10*c.size := by
  rw [call,Registers.size]
  exact size c

theorem invoke {c : Code M r} (room : p+r+2^w ≤ 2^v)
    (regs : d.regs (f 0) = .inl p) (mem : d.regs (f 1) = .inl (p+r))
    (e : ExecWithin w c (state r p d.mem) y n) :
    ∃ u, ExecWithin v (call f c) d u (10*n) ∧ Holds w v p d.mem y (Registers.view f u) ∧
      ∀ i, (∀ j, f j ≠ i) → u.regs i = d.regs i := by
  have h : Holds w v p d.mem (state r p d.mem) (Registers.view f d) :=
    ⟨room,regs,mem,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  exact Registers.call f (run h e)

end RAMLib.Algebraic.Spill
