import Algorithms.Matrix.Order.Theory.Packed
import Algorithms.Matrix.Order.Theory.Fractional
import Algorithms.Matrix.Workspace.Threshold

/-! Identify the price, mass on each side and common tie fraction of the abstract allocation under the matrix numbering. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

open Finset

def lower (x y : Vec n) (v : ℝ) := ∑ i, if v < -x i then y i else 0
def upper (x y : Vec n) (v : ℝ) := ∑ i, if v ≤ -x i then y i else 0

def choices (x : Vec n) (v f : ℝ) : Vec n :=
  fun i => if v < -x i then 1 else if -x i < v then 0 else f

def shares (x y : Vec n) (b : ℝ) :=
  let v := Tournament.price x y b
  choices x v (fraction b (lower x y v) (upper x y v))

theorem allocation {I : Type} [Fintype I] [DecidableEq I] (p d : I → ℝ) {b : ℝ}
    (nn : ∀ i, 0 ≤ d i) (pos : 0 < b) :
    let x := COO.flatten (fun i => -p i)
    let y := COO.flatten d
    let z := Order.allocate univ p d b
    Tournament.price x y b = z.price ∧ lower x y z.price ≤ b ∧ shares x y b = COO.flatten z.take := by
  intro x y z
  have price : Tournament.price x y b = z.price := by
    unfold Tournament.price x y z Order.allocate
    rw [COO.sum_flatten]
    dsimp only
    split
    next fit => rw [COO.quantile_flatten _ _ nn pos fit]
    rfl
  have lo : lower x y z.price = ∑ i with z.price < p i, d i := by
    rw [lower,sum_filter,← COO.sum_flatten (fun i => if z.price < p i then d i else 0)]
    simp [x,y,COO.flatten]
  have hi : upper x y z.price = ∑ i with z.price ≤ p i, d i := by
    rw [upper,sum_filter,← COO.sum_flatten (fun i => if z.price ≤ p i then d i else 0)]
    simp [x,y,COO.flatten]
  refine ⟨price,lo.le.trans ((Order.allocate_spec univ p d b pos (fun _ _ => nn _)).1.strict_mass
    (fun _ _ => nn _)),?_⟩
  simp only [shares,price,lo,hi]
  funext i
  simp only [choices,x,COO.flatten,neg_neg]
  rfl

end
end MatrixAlgorithms.Workspace
