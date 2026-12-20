module

public import RAMLib.GenericRAM.Composition
public import CslibFrontier.Computability.GenericRAM.Algebraic.Structured

/-!
# Returning encoded results

A slice representation states where the result lives and proves the pointer, contents
and extent valid at the execution width. This connects block contracts to Frontier's
function-level output convention.
-/

@[expose] public section

namespace RAMLib

open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r : ℕ} {α β : Type*}

namespace Algebraic

/-- The register points to a readable encoding of the entire result. -/
def slice (ret : Fin r) (enc : ValueEncoding (model K less) β) : Rep (model K less) r β :=
  fun w y t => ∃ ptr, t.regs ret = .inl ptr ∧ ptr < 2 ^ w ∧
    ptr + (enc.encode y).length ≤ 2 ^ w ∧ OutputsSlice t.mem ptr (enc.encode y) ∧
    ∀ v ∈ enc.encode y, admissible w v = true

/-- A zero output address and a scalar accumulator ready for the final store. -/
def scalarRegs (ret acc : Fin r) : Rep (model K less) r K :=
  fun _ x s => s.regs ret = .inl 0 ∧ s.regs acc = .inr x

/-- Write one field element at cell zero and leave its address in the return register. -/
theorem storeScalar (ret acc : Fin r) :
    Realizes (M := model K less) (.op (.store ret acc)) (scalarRegs ret acc)
      (slice ret encField) id (fun _ => 1) (Frame ∅ {0}) := by
  rintro w x s ⟨ptr, value⟩
  have run := Exec.store (k := w) (x := s) (addr := ret) (src := acc) (a := 0)
    (by simp [model, address, ptr]) (by simp [model, admissible, value])
  refine ⟨_, run.within, ⟨0, ptr, Nat.two_pow_pos _, ?_, ?_, ?_⟩, Frame.write ..⟩
  · simpa using (show 1 ≤ 2 ^ w from Nat.two_pow_pos _)
  · simp [OutputsSlice, Data.write, value]
  · simp [admissible]

end Algebraic

/-- Assemble a verified block returning a slice. The valid label proof and the extra halt
are required once for the whole program, even when it is composed of many blocks. -/
theorem Realizes.executesSlice {p : Code (model K less) r}
    {A : Rep (model K less) r α} {ret : Fin r} {enc : ValueEncoding (model K less) β}
    {f : α → β} {T : α → ℕ}
    {F : Data (model K less) r → Data (model K less) r → Prop}
    (h : Realizes p A (Algebraic.slice ret enc) f T F)
    {w : ℕ} {a : α} {s : Data (model K less) r}
    (hs : A w a s) (pc : p.size < 2 ^ w) :
    ∃ n, ExecutesSlice w (p.program ret) ⟨0, s⟩ (enc.encode (f a)) n ∧ n ≤ T a + 1 := by
  obtain ⟨_, ⟨_, hn, run⟩, ⟨_, addr, fit, room, mem, valid⟩, _⟩ := h w a s hs
  exact ⟨_, executesSlice_program run ret pc addr fit room mem valid, Nat.add_le_add_right hn 1⟩

end RAMLib
