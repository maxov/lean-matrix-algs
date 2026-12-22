import Algorithms.Matrix.Workspace.Reserved

/-! Frame for a contiguous range of scalar temporaries. Saved word pointers and both outer loop counters can remain live across the call. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

structure Band (a : ℕ) (s t : Machine) (p q : Slot) (i : Page) : Prop extends Reserved a s t p i where
  upper : ∀ r, q < r → get t r = get s r
  safe : ∀ r, get t r = get s r ∨ ∃ v, get t r = .inr v

theorem Before.refl (s : Machine) (i : Page) : Before a s s i :=
  ⟨rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem Before.band (h : Before a s t i) (p q : Slot) : Band a s t p q i :=
  ⟨h.reserved p,fun _ _ => congrFun h.regs _,fun _ => .inl (congrFun h.regs _)⟩

theorem Band.ready (e : Band a s t p q i) (lo : 34 ≤ p.val) (h : Ready w a s) : Ready w a t := by
  refine ⟨?_,fun j => (e.regs _ ?_).trans (h.ptr j),
    (e.regs _ ?_).trans h.zero,(e.regs _ ?_).trans h.one,h.fit⟩
  · intro j
    change real.validMove w (get t j) = true
    rcases e.safe j with eq|⟨v,eq⟩
    · rw [eq]; exact h.valid j
    rw [eq]; rfl
  · change j.val < p.val
    omega
  · change 32 < p.val; omega
  change 33 < p.val; omega

theorem Band.trans (h : Band a s t p q i) (e : Band a t u p q i) : Band a s u p q i := by
  refine ⟨h.toReserved.trans e.toReserved,fun _ lt => (e.upper _ lt).trans (h.upper _ lt),?_⟩
  intro j
  rcases e.safe j with eq|new
  · rw [eq]; exact h.safe j
  exact .inr new

theorem Band.set (h : Band a s t p q i) (le : p ≤ r) (hi : r ≤ q) (v : ℝ) :
    Band a s (put t r v) p q i := by
  refine ⟨h.toReserved.set le v,fun _ lt =>
    (get_other _ _ (hi.trans_lt lt).ne').trans (h.upper _ lt),?_⟩
  intro j
  by_cases eq : j = r
  · subst j; exact .inr ⟨v,get_put ..⟩
  rw [get_other _ _ eq]
  exact h.safe j

theorem Band.write (h : Band a s t p q i) (e : Changed a t u j) (le : i ≤ j) :
    Band a s u p q i := h.trans ((e.before le).band _ _)

theorem Band.relax {l m : Slot} (h : Band a s t p q i) (lo : l ≤ p) (hi : q ≤ m) (le : j ≤ i) :
    Band a s t l m j :=
  ⟨h.toReserved.shrink lo le,fun _ lt => h.upper _ (hi.trans_lt lt),h.safe⟩

end
end MatrixAlgorithms.Workspace
