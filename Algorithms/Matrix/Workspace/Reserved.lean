import Algorithms.Matrix.Workspace.Counter

/-! Reserve initial segments of both the saved registers and the page array for an outer loop. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

structure Reserved (a : ℕ) (s t : Machine) (p : Slot) (i : Page) : Prop where
  regs : ∀ q, q < p → get t q = get s q
  mem : ∀ j, j < base a i → t.mem j = s.mem j
  high : ∀ j, 64+32*a ≤ j → t.mem j = s.mem j

theorem Before.reserved (e : Before a s t i) (p : Slot) : Reserved a s t p i :=
  ⟨fun q _ => congrFun e.regs q,e.mem,e.high⟩

theorem Reserved.trans (h : Reserved a s t p i) (e : Reserved a t u p i) : Reserved a s u p i :=
  ⟨fun _ lt => (e.regs _ lt).trans (h.regs _ lt),fun _ lt => (e.mem _ lt).trans (h.mem _ lt),
    fun _ le => (e.high _ le).trans (h.high _ le)⟩

theorem Reserved.write (h : Reserved a s t p i) (e : Changed a t u j) (le : i ≤ j) :
    Reserved a s u p i := h.trans ((e.before le).reserved _)

theorem Reserved.shrink (h : Reserved a s t p i) (lo : q ≤ p) (le : j ≤ i) :
    Reserved a s t q j :=
  ⟨fun _ lt => h.regs _ (lt.trans_le lo),fun _ lt =>
    h.mem _ (lt.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)),h.high⟩

theorem Reserved.set (h : Reserved a s t p i) (le : p ≤ r) (v : ℝ) : Reserved a s (put t r v) p i :=
  ⟨fun _ lt => (get_other t v (lt.trans_le le).ne).trans (h.regs _ lt),h.mem,h.high⟩

theorem Reserved.vector (h : Reserved a s t p i) (v : Stored a s j x) (lt : j < i) :
    Stored a t j x := by
  have := apart a lt
  have := v.size
  exact ⟨v.size,fun k => (h.mem _ (by omega)).trans (v.data k)⟩

theorem Reserved.packed (h : Reserved a s t p i) (v : Packed a s j l) (lt : j < i) :
    Packed a t j l := by
  have := apart a lt
  have := v.size
  exact ⟨v.size,fun k hk => (h.mem _ (by omega)).trans (v.data k hk)⟩

theorem Stored.put_field (h : Stored a s i x) (q : Slot) (v : ℝ) : Stored a (put s q v) i x :=
  ⟨h.size,h.data⟩

theorem Packed.put_field (h : Packed a s i l) (q : Slot) (v : ℝ) : Packed a (put s q v) i l :=
  ⟨h.size,h.data⟩

end
end MatrixAlgorithms.Workspace
