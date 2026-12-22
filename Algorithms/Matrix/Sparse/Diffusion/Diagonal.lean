import Algorithms.Matrix.Sparse.Diffusion.OffDiagonal
import Algorithms.Matrix.Sparse.Diffusion.EndpointSum
import Algorithms.Matrix.Vector.Broadcast

/-! Use the diagonal output cells for the endpoint totals. Subtract
from the target mass and normalize in place, with guarded division. -/
noncomputable section
namespace MatrixAlgorithms.COO.Diffusion
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
variable {w n z q a p b : ℕ} {s t : D} {A : COO n n z} {d : Vec n}
local notation "Inv" => Source w q a A d
local notation "emit" => Record.Writer w (4 : Reg) (q+n) a Inv

def residual (A : COO n n z) (d : Vec n) : Vec n :=
  fun i => (d i - endpointSum A i) / d i

def normalize : Block := .seq (.op (.copy 2 14)) <| .seq (.op (.copy 5 18))
  (update (.seq (pair 4) Scalar.subFrom.divRight.code))

def diagonalValues : Block := advance (.seq sumEndpoints normalize)

theorem diagonalValues_spec : emit diagonalValues (fieldCells (residual A d)) (18*n+22*z+20+1) := by
  apply advance_spec (k := n) (by simp [fieldCells]) (by rfl)
  intro p s h ptr lo hi
  obtain ⟨u,first,g,addr,total,fr⟩ := sumEndpoints_spec h ptr lo hi
  have := h.fit
  have size := exec_copy (dst := 2) g.dim (by omega : n < 2^w)
  have base := exec_copy (s := u.set 2 (.inl n)) (a := 18) (dst := 5) (n := q)
    g.mass (by omega : q < 2^w)
  let v := (u.set 2 (.inl n)).set 5 (.inl q)
  obtain ⟨t,last,_,out,keep,rest⟩ := zip_spec (s := v) (w := w) (q := q) (lhs := 4)
    Scalar.subFrom.divRight.correct ⟨g.one,rfl⟩ addr rfl addr (by decide)
    (by omega) (by omega) (by omega) (by omega) (by omega) (.inl lo) total g.vec
  have run : ExecWithin w normalize u t (14*n+5) :=
    (size.seq (base.seq last)).within.mono (by change 1+(1+(1+(n*14+2))) ≤ _; omega)
  exact ⟨t,(first.seq run).mono (by omega),(keep 4 (by decide)).trans addr,
    keep 2 (by decide),fields out,fun j hj => (rest j hj).trans (fr j hj)⟩

end MatrixAlgorithms.COO.Diffusion
