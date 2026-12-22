module
public import Algorithms.Machine.RAM.Iterations
public import Algorithms.Machine.Algebraic.Function

/-! Return a readable slice after a space-checked computation.
The same assembled program witnesses the output, time through halt
and bound on modified memory at arbitrary prefixes. -/
public section
namespace RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

theorem checkedCells {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w n B ptr : ℕ} {p : Code (model K less) r} {s t : Data (model K less) r}
    {ret : Fin r} {xs : List (ℕ ⊕ K)}
    (run : Clock.Checked w p s t n B) (pc : p.size < 2 ^ w)
    (addr : t.regs ret = .inl ptr) (fit : ptr < 2^w) (room : ptr+xs.length ≤ 2^w)
    (mem : OutputsSlice t.mem ptr xs) (valid : ∀ v ∈ xs, admissible w v = true) :
    (∃ j, ExecutesSlice w (p.program ret) ⟨0,s⟩ xs j ∧ j ≤ n+1) ∧
    ∀ fuel, Clock.Space w (p.program ret) fuel ⟨0,s⟩ B := by
  obtain ⟨j,le,exec,space⟩ := run
  refine ⟨⟨_,executesSlice_program exec ret pc addr fit room mem valid,Nat.succ_le_succ le⟩,
    space.finish exec ret ?_ ?_⟩
  · exact fun _ hi => decide_eq_true (hi.trans_lt pc)
  rw [addr]
  exact decide_eq_true fit

theorem slice.checked {K β : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w n B : ℕ} {p : Code (model K less) r} {s t : Data (model K less) r}
    {ret : Fin r} {enc : ValueEncoding (model K less) β} {b : β}
    (out : slice ret enc w b t) (run : Clock.Checked w p s t n B) (pc : p.size < 2 ^ w) :
    (∃ j, ExecutesSlice w (p.program ret) ⟨0,s⟩ (enc.encode b) j ∧ j ≤ n+1) ∧
    ∀ fuel, Clock.Space w (p.program ret) fuel ⟨0,s⟩ B := by
  obtain ⟨_,addr,fit,room,mem,valid⟩ := out
  exact checkedCells run pc addr fit room mem valid

end RAMLib.Algebraic
