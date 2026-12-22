import Algorithms.Matrix.Workspace.Pointwise

/-! Initialization and preservation of persistent input pages across a batch of operations. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

def fill (p q : Slot) (i : Page) : Program :=
  invokeWith [(1,33),(2,p),(4,slot i),(8,q)] (alloc 4 2 3 1 8)

theorem fill_spec {c : ℝ} (h : Ready w a s) (len : get s p = .inl n)
    (value : get s q = .inr c) (size : n < a) (i : Page) :
    ∃ t, ExecWithin w (fill p q i) s t (4+(4*n+3)) ∧
      Stored a t i (fun _ : Fin n => c) ∧ Changed a s t i := by
  apply write_spec h (by simp only [List.map_cons,List.map_nil]; decide) size
  intro d mem setup
  simp only [List.map_cons,List.map_nil,List.cons.injEq,h.one,h.ptr] at setup
  obtain ⟨one,num,dest,v,_⟩ := setup
  have := h.room i
  obtain ⟨e,run,_,_,_,out,fr⟩ := alloc_spec (limit := 3) dest (num.trans len) one
    (v.trans value) (by omega : base a i+n < 2^w) rfl (by decide) (by decide) (by decide)
  exact ⟨e,run.within,fun j => out _ j.isLt,fun j hj => fr.mem j (by simp; omega)⟩

structure Before (a : ℕ) (s t : Machine) (i : Page) : Prop where
  regs : get t = get s
  mem : ∀ j, j < base a i → t.mem j = s.mem j
  high : ∀ j, (64+32*a) ≤ j → t.mem j = s.mem j

theorem Changed.before (h : Changed a s t i) (le : j ≤ i) : Before a s t j :=
  ⟨h.regs,fun l lt => h.mem l (.inl (lt.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _))),
    fun l ge => h.mem l (.inr (by rw [base,Nat.add_assoc,← Nat.succ_mul]; exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt) _).trans ge))⟩

theorem Before.trans (h : Before a s t i) (g : Before a t u i) : Before a s u i :=
  ⟨g.regs.trans h.regs,fun l lt => (g.mem l lt).trans (h.mem l lt),
    fun l ge => (g.high l ge).trans (h.high l ge)⟩

theorem Before.thenWrite (h : Before a s t i) (g : Changed a t u j) (le : i ≤ j) :
    Before a s u i := h.trans (g.before le)

theorem Before.shrink (h : Before a s t i) (le : j ≤ i) : Before a s t j :=
  ⟨h.regs,fun l lt => h.mem l (lt.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)),h.high⟩

theorem Before.ready (h : Before a s t i) (g : Ready w a s) : Ready w a t := g.keep h.regs

theorem Before.vector (h : Before a s t i) (v : Stored a s j x) (lt : j < i) :
    Stored a t j x := by
  have := apart a lt
  have := v.size
  exact ⟨v.size,fun k => (h.mem _ (by omega)).trans (v.data k)⟩

theorem Before.packed (h : Before a s t i) (v : Packed a s j l) (lt : j < i) :
    Packed a t j l := by
  have := apart a lt
  have := v.size
  exact ⟨v.size,fun k hk => (h.mem _ (by omega)).trans (v.data k hk)⟩

end
end MatrixAlgorithms.Workspace
