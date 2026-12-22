module
public import Algorithms.Machine.Randomness.Online.Buffer
public import Algorithms.Machine.RAM.Registers

/-! Use a random table with subroutines that see a smaller register
bank. The sampler's embedding is transported along the same renaming. -/
@[expose] public section
namespace RAMLib.Online.Buffer
open Cslib GenericRAM.Algebraic Flat Registers
variable {r k p n i : ℕ} {s : Source} {x y : Data k} {a : Fin 6 ↪ Fin r} {f : Fin r ↪ Fin k}

theorem Input.lift (h : Input s a p n (view f x)) : Input s (a.trans f) p n x :=
  ⟨h.room,h.idx,h.len,h.base,h.one⟩

theorem Prefix.restrict {t : Fin n → s.Digit} (h : Prefix s (a.trans f) p x i t y) :
    Prefix s a p (view f x) i t (view f y) :=
  ⟨h.le,h.idx,fun j h₀ h₄ h₅ => h.reg (f j) (f.injective.ne h₀)
    (f.injective.ne h₄) (f.injective.ne h₅),h.cells,h.frame⟩

end RAMLib.Online.Buffer
