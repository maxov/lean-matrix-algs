import Algorithms.Machine.Algebraic.Spill.Invoke
import Algorithms.Matrix.Workspace.Output

/-! Place a workspace inside the memory of another RAM program.
The header occupies the saved-register slots directly. Pages start
at the same offsets relative to the virtual machine's memory base. -/
noncomputable section
namespace MatrixAlgorithms.Workspace.Segment
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {p a w n : ℕ} {mem : ℕ → Cell} {args : ℕ → Cell} {i : Page} {xs : Cells}
    {d : Data real 6} {t : Machine} {x : Vec n}

def width (a : ℕ) := Nat.log2 (64+32*a)+1

def space (a : ℕ) := 88+2^width a

theorem fit (a : ℕ) : 64+32*a < 2^width a := Nat.lt_log2_self

theorem space_le (a : ℕ) : space a ≤ 216+64*a := by
  have := Nat.log2_self_le (by omega : 64+32*a ≠ 0)
  rw [space,width,pow_succ]
  omega

def page (p a : ℕ) (i : Page) := p+88+base a i

def input (p : ℕ) (mem : ℕ → Cell) : Machine := Spill.state 88 p mem

theorem header (cells : OutputsSlice mem (p+24) (List.ofFn (registers a args))) :
    get (input p mem) = registers a args := by
  funext j
  have eq := cells j.val (by simp)
  change mem (p+(24+j.val)) = _
  simpa only [List.getElem_ofFn,Fin.eta,Nat.add_assoc] using eq

theorem ready (cells : OutputsSlice mem (p+24) (List.ofFn (registers a args)))
    (valid : ∀ j, 34 ≤ j → j < 64 → admissible (width a) (args j) = true) :
    Ready (width a) a (input p mem) :=
  Ready.of_registers (header cells) (fit a) valid

theorem pack (size : xs.length < a) (data : OutputsSlice mem (page p a i) xs) :
    Packed a (input p mem) i xs := by
  refine ⟨size,fun j hj => ?_⟩
  change mem (p+88+(base a i+j)) = _
  rw [← Nat.add_assoc]
  exact data _ hj

theorem unpack (h : Spill.Holds (width a) w p mem t d) (data : Packed a t i xs) :
    OutputsSlice d.mem (page p a i) xs := by
  intro j hj
  have le : base a i+a ≤ 64+32*a := by
    rw [base,Nat.add_assoc,← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt) _
  have lt := hj.trans data.size
  rw [page,Nat.add_assoc (p+88)]
  exact (h.data _ ((Nat.add_lt_add_left lt _).trans_le le |>.trans (fit a))).trans (data.data j hj)

theorem fields_at (h : Spill.Holds (width a) w p mem t d) (data : Stored a t i x) :
    OutputsSlice d.mem (page p a i) (fields x) := unpack h data.fields

end MatrixAlgorithms.Workspace.Segment
