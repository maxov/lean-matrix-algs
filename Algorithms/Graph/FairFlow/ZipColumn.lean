import Algorithms.Graph.FairFlow.ApplyLayers
import Algorithms.Matrix.Vector.Scalar

/-! Lift a certified scalar expression to two regional columns.
Only pointwise equality on the region is required. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} [Fintype V] [DecidableEq V] {A : Finset V} {s : D}
    {p q r w : ℕ} {lhs : Reg} {f : ℝ → ℝ → ℝ} {x y z : V → ℝ}

def zipColumn (lhs : Reg) (op : Scalar f) :=
  Kernel.update (.seq (Kernel.pair lhs) op.code)

theorem zipColumn_spec (op : Scalar f) (head : Kernel.Bounds s A.card)
    (left : s.regs lhs = .inl p) (right : s.regs 5 = .inl q) (dst : s.regs 4 = .inl r)
    (live : Kernel.Protected lhs)
    (hr : r+A.card < 2^w) (hp : p+A.card ≤ 2^w) (hq : q+A.card ≤ 2^w)
    (sx : p+A.card ≤ r ∨ r ≤ p) (sy : q+A.card ≤ r ∨ r ≤ q)
    (hx : OutputsSlice s.mem p (column A x)) (hy : OutputsSlice s.mem q (column A y))
    (eq : ∀ v ∈ A, z v = f (x v) (y v)) :
    ∃ t, Exec w (zipColumn lhs op) s t (1+(A.card*(4+op.cost+3+2)+2)) ∧
      OutputsSlice t.mem r (column A z) ∧ Kernel.Keep s t ∧ Kernel.Outside s t r A.card := by
  have size := Fintype.card_coe A
  obtain ⟨t,go,_,out,keep,fr⟩ := Kernel.zip_spec (w := w) op.correct
    (n := Fintype.card ↥A) (by rwa [size]) left right dst live
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ((column_iff _).mp hx) ((column_iff _).mp hy)
  rw [size] at go fr
  refine ⟨t,go,(column_iff _).mpr ?_,keep,fr⟩
  convert out using 1
  funext j
  exact eq _ (A.equivFin.symm (physical A j)).property

end GraphAlgorithms.Congestion.Network.Traversal
