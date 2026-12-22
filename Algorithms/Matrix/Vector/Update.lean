import Algorithms.Matrix.Core.Memory
import Algorithms.Machine.Algebraic.Tabulate

/-! In-place vector updates. Registers 0, 1 and 2 hold zero, one and the length.
Register 3 is the counter. Register 4 points to the output, and the element block
produces its result in 8. The surrounding computation can use 12 and above. -/
namespace MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

abbrev Protected (j : Reg) := j ≠ 3 ∧ (j.val < 8 ∨ 12 ≤ j.val)

def Keep (s t : D) := ∀ j, Protected j → t.regs j = s.regs j

def Outside (s t : D) (p n : ℕ) :=
  ∀ a, a < p ∨ p + n ≤ a → t.mem a = s.mem a

/-- Every store, including a temporary one, must land in this interval. -/
abbrev Writes (w : ℕ) (c : Block) (s : D) (p n : ℕ) :=
  WritesIn (M := real) w c s (Set.Ico p (p+n))

structure Bounds (s : D) (n : ℕ) : Prop where
  one : s.regs 1 = .inl 1
  len : s.regs 2 = .inl n

theorem Keep.trans {s t u : D} (h : Keep s t) (g : Keep t u) : Keep s u :=
  fun j hj => (g j hj).trans (h j hj)

theorem protected_ne {j : Reg} (h : Protected j) :
    j ≠ 3 ∧ j ≠ 8 ∧ j ≠ 9 ∧ j ≠ 10 ∧ j ≠ 11 := by
  refine ⟨h.1, ?_, ?_, ?_, ?_⟩
  all_goals rintro rfl; revert h; decide

variable {n w p b : ℕ} {s : D} {z : Fin n → ℕ ⊕ ℝ}

def slots : Tabulate 24 := ⟨3,2,1,4,8,10,by decide,by decide⟩

abbrev Prefix := Tabulate.Prefix (K := ℝ) (less := fun x y => some (decide (x < y)))
  (n := n) slots Protected

def update (element : Block) : Block := slots.program element

/-- An element block may read the current cell, even when it doubles as its own output.
Its cost includes all computations needed to produce the new value. -/
theorem updateCells_spec {element : Block} (valid : ∀ j, admissible w (z j) = true)
    (header : Bounds s n) (base : s.regs 4 = .inl p)
    (fit : n < 2 ^ w) (room : p + n ≤ 2 ^ w)
    (pure : readOnly element) (eval : ∀ (j : Fin n) d, Prefix s p z j.val d →
      ∃ e, Exec w element d e b ∧ e.regs 8 = z j ∧ e.regs 3 = .inl j.val ∧
        Keep d e ∧ e.mem = d.mem) :
    ∃ t, Exec w (update element) s t (1 + (n * (b + 3 + 2) + 2)) ∧
      Writes w (update element) s p n ∧ (∀ j : Fin n, t.mem (p+j.val) = z j) ∧ Keep s t ∧ Outside s t p n :=
  slots.spec Protected (fun _ h => ⟨h.1,(protected_ne h).2.2.2.1⟩)
    (by decide) valid header.one header.len base fit room pure eval

/-- Field entries are admissible at every width. -/
theorem update_spec {element : Block} {v : Vec n}
    (header : Bounds s n) (base : s.regs 4 = .inl p)
    (fit : n < 2 ^ w) (room : p + n ≤ 2 ^ w)
    (pure : readOnly element) (eval : ∀ (j : Fin n) d, Prefix s p (fun i => .inr (v i)) j.val d →
      ∃ e, Exec w element d e b ∧ e.regs 8 = .inr (v j) ∧ e.regs 3 = .inl j.val ∧
        Keep d e ∧ e.mem = d.mem) :
    ∃ t, Exec w (update element) s t (1 + (n * (b + 3 + 2) + 2)) ∧
      Writes w (update element) s p n ∧ Holds t p v ∧ Keep s t ∧ Outside s t p n :=
  updateCells_spec (z := fun i => .inr (v i)) (fun _ => rfl) header base fit room pure eval

end
end MatrixAlgorithms.Kernel
