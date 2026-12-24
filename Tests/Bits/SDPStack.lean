import Algorithms.Solvers.SDP.Binary.Stack
import Algorithms.Solvers.SDP.Theory.Form
import Mathlib.LinearAlgebra.Matrix.Notation

/-! A linear inequality, a zero-order block, and a symmetric pencil.
The stacked representation must preserve the shared margin, even if it
is negative, and charge the dense zero padding. -/
namespace Tests.Bits.SDPStack
open MatrixAlgorithms MatrixAlgorithms.SDP MatrixAlgorithms.SDP.Binary
open Turing.MultiTapeTM Cslib

private def L : System 2 :=
  [Form.ge (Form.const 3 - Form.coord 1), ⟨0,0,fun _ => 0,rfl,fun _ => rfl⟩,
    ⟨2,!![4,1;1,2],![!![1,0;0,0],!![0,-1;-1,0]],by decide,by decide⟩]

#guard System.orderSum L == 3
#guard (Stack.assemble 2 (blocks L)).1.rows == [[3,0,0],[0,4,1],[0,1,2]]
#guard (Stack.assemble 2 (blocks L)).2.map RowTable.rows ==
    [[[0,0,0],[0,1,0],[0,0,0]], [[-1,0,0],[0,0,-1],[0,-1,0]]]
#guard (Stack.assemble 2 []).2.map RowTable.rows == [[],[]]
#guard (Stack.assemble 2 (blocks L)) == pack (System.stack L)

example (x : Fin 2 → ℝ) :
    (System.stack L).Margin (-1/8) x ↔ System.Margin L (-1/8) x :=
  System.stack_margin L _ _

example : ComputableInPolyTime (fun a : Input => pack (System.stack a.2)) enc encData :=
  encoded_stack_polyTime

end Tests.Bits.SDPStack
