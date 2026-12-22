import Algorithms.Matrix.Workspace.Reserved

/-! Keep a contiguous interval of pages live and everything above the workspace live while a callee uses pages on both sides. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

variable {lo hi : Page}

structure PageRange (a : ℕ) (s t : Machine) (p : Slot) (lo hi : Page) : Prop where
  regs : ∀ j, j < p → get t j = get s j
  mem : ∀ j, base a lo ≤ j → j < base a hi → t.mem j = s.mem j
  high : ∀ j, 64+32*a ≤ j → t.mem j = s.mem j

theorem PageRange.refl (s : Machine) (p : Slot) (lo hi : Page) : PageRange a s s p lo hi :=
  ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl⟩

theorem PageRange.trans (e : PageRange a s t p lo hi) (f : PageRange a t u p lo hi) :
    PageRange a s u p lo hi :=
  ⟨fun j lt => (f.regs j lt).trans (e.regs j lt),
   fun j h k => (f.mem j h k).trans (e.mem j h k),
   fun j le => (f.high j le).trans (e.high j le)⟩

theorem PageRange.set (e : PageRange a s t p lo hi) (le : p ≤ q) (c : ℝ) :
    PageRange a s (put t q c) p lo hi :=
  ⟨fun _ lt => (get_other _ _ (lt.trans_le le).ne).trans (e.regs _ lt),e.mem,e.high⟩

theorem base_mono (a : ℕ) (le : i ≤ j) : base a i ≤ base a j :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _

theorem PageRange.write (e : PageRange a s t p lo hi) (f : Changed a t u i) (ne : i < lo ∨ hi ≤ i) :
    PageRange a s u p lo hi := by
  refine ⟨fun j lt => (congrFun f.regs j).trans (e.regs j lt),?_,
    fun j le => ((f.before le_rfl).high j le).trans (e.high j le)⟩
  intro j h k
  refine (f.mem j ?_).trans (e.mem j h k)
  exact ne.elim (fun lt => .inr ((apart a lt).trans h))
    (fun le => .inl (k.trans_le (base_mono a le)))

theorem Reserved.window (e : Reserved a s t p hi) (lo : Page) (le : q ≤ p) :
    PageRange a s t q lo hi :=
  ⟨fun _ lt => e.regs _ (lt.trans_le le),fun j _ k => e.mem j k,e.high⟩

theorem PageRange.vector (e : PageRange a s t p lo hi) (v : Stored a s i x) (h : lo ≤ i) (k : i < hi) :
    Stored a t i x := by
  have := v.size
  have := apart a k
  exact ⟨v.size,fun j => (e.mem _ ((base_mono a h).trans (Nat.le_add_right ..))
    (by omega)).trans (v.data j)⟩

end
end MatrixAlgorithms.Workspace
