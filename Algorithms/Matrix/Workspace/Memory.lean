import Algorithms.Machine.RAM.Invoke
import Algorithms.Machine.Algebraic.Region
import Algorithms.Matrix.Vector.Kernel

/-! A fixed register file for repeated kernel calls. The first 24
registers belong to the callee. Half the saved registers point to
equal-size regions of memory. The others carry dimensions and scalars. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section

abbrev Page := Fin 32
abbrev Slot := Fin 64
abbrev Machine := Data real (24+64)
abbrev Program := Code real (24+64)

def slot (i : Page) : Slot := i.castAdd 32
def base (a : ℕ) (i : Page) := 64+i.val*a
def get (s : Machine) : Slot → ℕ ⊕ ℝ := bank (r := 24) (n := 64) s

structure Ready (w a : ℕ) (s : Machine) : Prop where
  valid : Valid (r := 24) (n := 64) w s
  ptr : ∀ i, get s (slot i) = .inl (base a i)
  zero : get s 32 = .inl 0
  one : get s 33 = .inl 1
  fit : (64+32*a) < 2^w

structure Stored (a : ℕ) (s : Machine) (i : Page) {n : ℕ} (x : Vec n) : Prop where
  size : n < a
  data : ∀ j : Fin n, s.mem (base a i+j.val) = .inr (x j)

structure Packed (a : ℕ) (s : Machine) (i : Page) (l : Cells) : Prop where
  size : l.length < a
  data : OutputsSlice s.mem (base a i) l

structure Changed (a : ℕ) (s t : Machine) (i : Page) : Prop where
  regs : get t = get s
  mem : UnchangedOutside s t (base a i) a

variable {a m n w : ℕ} {s t u : Machine} {i j k : Page} {x : Vec n} {l : Cells}

theorem apart (a : ℕ) (h : i < j) : base a i+a ≤ base a j := by
  rw [base,base,Nat.add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem separated (a : ℕ) (ne : i ≠ j) : base a i+a ≤ base a j ∨ base a j+a ≤ base a i :=
  (lt_or_gt_of_ne ne).imp (apart _) (apart _)

theorem Ready.room (h : Ready w a s) (i : Page) : base a i+a < 2^w := by
  rw [base,Nat.add_assoc,← Nat.succ_mul]
  exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt) _) h.fit

theorem Ready.keep (h : Ready w a s) (eq : get t = get s) : Ready w a t := by
  refine ⟨fun j => ?_,fun i => by rw [eq,h.ptr],by rw [eq,h.zero],by rw [eq,h.one],h.fit⟩
  exact (congrArg (real.validMove w) (congrFun eq j)).trans (h.valid j)

theorem Changed.trans (e : Changed a s t i) (h : Changed a t u i) : Changed a s u i :=
  ⟨h.regs.trans e.regs,fun j o => (h.mem j o).trans (e.mem j o)⟩

theorem Changed.ready (e : Changed a s t i) (h : Ready w a s) : Ready w a t := h.keep e.regs

theorem Changed.vector (e : Changed a s t i) (v : Stored a s j x) (ne : j ≠ i) :
    Stored a t j x := by
  have := separated a ne
  have := v.size
  exact ⟨v.size,fun k => (e.mem _ (by omega)).trans (v.data k)⟩

theorem Changed.packed (e : Changed a s t i) (v : Packed a s j l) (ne : j ≠ i) :
    Packed a t j l := by
  have := separated a ne
  have := v.size
  exact ⟨v.size,fun k hk => (e.mem _ (by omega)).trans (v.data k hk)⟩

/-- A framed kernel with one output suffices for a call on any page.
The callee can destroy every one of its own registers. -/
theorem write_spec {args : List (Reg × Slot)} {body : Block} {cost : ℕ}
    (h : Ready w a s) (nd : (args.map Prod.fst).Nodup) (size : n < a)
    (call : ∀ d : D, d.mem = s.mem →
      args.map (fun z => d.regs z.1) = args.map (fun z => get s z.2) →
      ∃ e, ExecWithin w body d e cost ∧ Holds e (base a i) x ∧ Outside d e (base a i) n) :
    ∃ t, ExecWithin w (invokeWith args body) s t (args.length+cost) ∧
      Stored a t i x ∧ Changed a s t i := by
  obtain ⟨t,run,regs,out,rest⟩ := invokeWith_spec (P := fun e =>
    Holds e (base a i) x ∧ ∀ j, j < base a i ∨ base a i+n ≤ j → e.mem j = s.mem j)
    (body := body) (cost := cost) h.valid nd (by
      intro d mem setup
      obtain ⟨e,run,out,rest⟩ := call d mem setup
      exact ⟨e,run,out,fun j hj => (rest j hj).trans (congrFun mem j)⟩)
  exact ⟨t,run,⟨size,out⟩,regs,fun j hj => rest j (by omega)⟩

end
end MatrixAlgorithms.Workspace
