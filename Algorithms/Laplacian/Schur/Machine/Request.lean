import Algorithms.Laplacian.Schur.Machine.Assemble
import Algorithms.Matrix.Operator.Contiguous
import Algorithms.Solvers.Chebyshev.Accuracy
import Computation.Record.Build

/-!
# Turning a raw network into a Chebyshev request

The input has two length-prefixed vectors, one positive tolerance and
one row-major square matrix. Materializing the preconditioner immediately
after the matrix leaves the original matrix intact. Slide the matrix
left by three cells to make room for the two solver headers.
-/
noncomputable section
namespace GraphAlgorithms.Schur.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic

structure Request where
  n : ℕ
  A : Mat n
  x : Vec n
  b : Vec n
  ε : ℝ
  net : Network A
  pos : 0 < ε

namespace Request
variable {w : ℕ} {s : D} (u : Request)

def enc : ValueEncoding real Request :=
  (encProd (encProd vectorEnc vectorEnc) (encProd encReal Dense.squareEnc)).comap
    (fun u => ((List.ofFn u.x,List.ofFn u.b),u.ε,⟨u.n,u.A⟩)) (by
      rintro ⟨n,A,x,b,ε,_,_⟩ ⟨m,B,y,c,δ,_,_⟩ h
      simp only [Prod.mk.injEq,Dense.Square.mk.injEq] at h
      obtain ⟨⟨hx,hb⟩,rfl,rfl,hA⟩ := h
      cases eq_of_heq hA
      rw [List.ofFn_injective hx,List.ofFn_injective hb])

def vectors : Cells :=
  vectorEnc.encode (List.ofFn u.x) ++ vectorEnc.encode (List.ofFn u.b)

abbrev before (n : ℕ) := n+1+(n+1)
abbrev matrix (n : ℕ) := before n+1
abbrev origin (n : ℕ) := matrix n+3
abbrev middle (n : ℕ) := matrix n+n*n
abbrev aux (n : ℕ) := origin n+n*n
abbrev final (n : ℕ) := aux n+n*n
def reserve (n : ℕ) := stackEnd (origin n) n + 3*n+4

theorem vectors_length : u.vectors.length = before u.n := by
  rw [vectors,List.length_append,vector_cells,vector_cells]
  simp only [List.length_cons,List.length_ofFn,before]

theorem layout : enc.encode u = u.vectors ++ .inr u.ε :: .inl u.n :: .inl u.n ::
    .inl (u.n*u.n) :: flatCells u.A := by
  change u.vectors ++ ([.inr u.ε] ++ Dense.tableEnc.encode ⟨u.n,u.n,u.A⟩) = _
  rw [Dense.cells,vector_cells]
  rfl

def problem : Chebyshev.RAM.Problem Dense.Mat Dense.Mat :=
  ⟨u.n,u.A,Halving.dense u.A,u.x,u.b,Halving.lower u.n,Halving.upper u.n,u.ε,
    (Halving.inner u.n).positive,(Halving.inner u.n).ordered,u.pos⟩

abbrev prepared := (Chebyshev.RAM.Problem.encoding contiguous contiguous).encode u.problem

def controls (n : ℕ) : Cells := [.inr (Halving.lower n),.inl 0,.inl (n*n)]
def criteria : Cells := [.inr (Halving.upper u.n),.inr u.ε]

theorem staged : u.prepared = u.vectors ++ (.inl (u.n*u.n) ::
    (flatCells u.A ++ (controls u.n ++ (flatCells (Halving.dense u.A) ++ u.criteria)))) := by
  change (Chebyshev.RAM.enc contiguous contiguous).encode u.problem.raw ++ [.inr u.ε] = _
  rw [Chebyshev.RAM.layout,Preconditioned.layout]
  let x := vectorEnc.encode (List.ofFn u.x)
  let b := vectorEnc.encode (List.ofFn u.b)
  change ((x ++ (b ++ cellsEnc.encode (flatCells u.A))) ++
    (.inr (Halving.lower u.n) :: .inl 0 :: .inl (flatCells (Halving.dense u.A)).length ::
      flatCells (Halving.dense u.A))) ++ [.inr (Halving.upper u.n)] ++ [.inr u.ε] = _
  simp [cells_encode,vectors,x,b,controls,criteria]

theorem capacity (n : ℕ) :
    6 ≤ origin n ∧ stackEnd (origin n) n ≤ reserve n ∧
      origin n ≤ reserve n ∧ final n + 2 ≤ reserve n ∧
      middle n + 3 = aux n ∧ n*n < reserve n := by
  unfold reserve stackEnd final aux origin middle matrix before
  omega

theorem limit : Chebyshev.RAM.limit contiguous contiguous u.problem.raw ≤ reserve u.n := by
  simp only [Chebyshev.RAM.limit,Chebyshev.RAM.extent,Preconditioned.extent,Preconditioned.pre,
    Preconditioned.tail,Operator.Request.limit,Operator.Request.base,Operator.Request.right,
    Preconditioned.request,Chebyshev.RAM.Input.problem,Chebyshev.RAM.Problem.raw,
    problem,contiguous,flat_length,reserve,stackEnd,origin,matrix,before]
  omega


theorem fits (room : reserve u.n < 2^w) : InputFits w (enc.encode u) := by
  obtain ⟨_,_,_,fit,_,many⟩ := capacity u.n
  have n := (Nat.le_mul_self u.n).trans_lt (many.trans room)
  rw [layout]
  constructor
  · rw [List.length_append,vectors_length]
    simp only [List.length_cons,flat_length]
    unfold final aux origin matrix at fit
    omega
  rw [vectors,vector_cells,vector_cells]
  intro v hv
  simp only [List.mem_append,List.mem_cons,List.mem_ofFn,flatCells] at hv
  rcases hv with ((rfl|⟨_,rfl⟩)|rfl|⟨_,rfl⟩)|rfl|rfl|rfl|rfl|⟨_,rfl⟩ <;>
    first | rfl | exact decide_eq_true n | exact decide_eq_true (many.trans room)

end Request
end GraphAlgorithms.Schur.Machine
