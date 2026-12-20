import RAMLib
import Mathlib.Data.List.OfFn

/-! Register layout and input convention for the edge-list energy program. -/
namespace GraphAlgorithms
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

namespace Scan
abbrev D := Data real 12
abbrev Block := Code real 12
abbrev Cells := List (ℕ ⊕ ℝ)

def initial (l : Cells) : D := (State.initList (M := real) (r := 12) (.inl 0) l).data

theorem cell {l : Cells} {s : D} {i : ℕ} {v : ℕ ⊕ ℝ}
    (stored : OutputsSlice s.mem 0 l) (h : l[i]? = some v) : s.mem i = v := by
  obtain ⟨hi,e⟩ := List.getElem?_eq_some_iff.mp h
  simpa [e] using stored i hi

/-- Registers 0–4 hold zero, length, index, one and accumulator. -/
def test : Cond real 12 := RAMLib.Algebraic.belowLength 2 1

structure Header (m i : ℕ) (d : D) : Prop where
  le : i ≤ m
  zero : d.regs 0 = .inl 0
  len : d.regs 1 = .inl m
  idx : d.regs 2 = .inl i
  one : d.regs 3 = .inl 1

def program (setup body : Block) : Block :=
  .seq setup (.seq (.loop test body) (.op (.store 0 4)))

end Scan
end
end GraphAlgorithms
