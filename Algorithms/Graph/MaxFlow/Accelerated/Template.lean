import Algorithms.Graph.MaxFlow.Accelerated.Solve
import Algorithms.Graph.MaxFlow.Fixed.Template

/-! The accelerated continuation is one parameterized program. It uses
the same measured vertex, edge, retained-edge and scale parameters as
the fair solver, with a larger, statically bounded nested workspace. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Accelerated.Compile
open MatrixAlgorithms MatrixAlgorithms.Workspace RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic Balance
open RAMLib.Parameters (Word Template)
open Fixed.Dimensions

def addr (d : Fixed.Dimensions) :=
  max d.addr (Expanded.limit (pitch d.n d.k d.b) d.k d.n d.m)

def endBank (d : Fixed.Dimensions) := endAt (addr d) d.n d.k (d.b+1)

def program (d : Fixed.Dimensions) :=
  solve (Compiler.builder (Fin d.n) d.kept d.b) d.n d.m d.k d.b (addr d)
    (Compiler.rows (Fin d.n) d.kept d.b)

theorem addr_word : Word bank (fun d => addr d) := by
  have hn := params.vertices
  have hm := params.input
  have hk : Word bank k := params.edges
  have hb := params.scale
  have hp := Fixed.Dimensions.base
  simp only [addr,Expanded.limit,Expanded.offset,Expanded.start,pitch,stride,dim,page]
  parameter_arith

theorem end_word : Word bank (fun d => endBank d) := by
  have hn := params.vertices
  have hk : Word bank k := params.edges
  have hb := params.scale
  have hp := addr_word
  simp only [endBank,endAt,ownerBase,ownerSize,COO.height,COO.weights,COO.columns]
  parameter_arith

set_option maxHeartbeats 1200000 in
theorem template : Template bank (fun d => program d) := by
  have hn := params.vertices
  have hm := params.input
  have hk : Word bank k := params.edges
  have hb := params.scale
  have hp := addr_word
  have hq := params.rows_word
  have build := params.builder_code
  have config := configure_template hn hm hk hb hp end_word
  have he := end_word
  simp only [endBank] at he config
  simp only [program,solve,finishUsing,Traversal.resumeRows,stage,convert,setup,loadPages,
    transfer,copyAt,compactSize,COO.height,COO.weights,COO.columns,ownerBase,ownerSize,
    Workspace.base,Expanded.start,pitch,stride,dim,page,finish,Search.run,Search.prepare,
    Search.pointers,RAMLib.BoxSimplex.Pages.xp,RAMLib.BoxSimplex.Pages.yp,entries]
  parameter_code <;> parameter_arith

variable {V E : Type} [Fintype V] [Fintype E] (G : Network V E)

theorem program_eq (pos : 0 < Fintype.card V) :
    program (Fixed.dimensions G pos) = continuation G := by
  obtain ⟨builder,ptr,rows⟩ := Fixed.parameters_eq G pos
  rw [program,addr,builder,ptr,rows,Fixed.retained]
  rfl

theorem space : ∃ i, ∀ {V E : Type} [Fintype V] [Fintype E] (G : Network V E),
    0 < Fintype.card V → ∀ w,
    Parameters.width (Fintype.card V+Fintype.card E+2^G.autoBits) i ≤ w → top G < 2^w := by
  obtain ⟨i,hi⟩ := Parameters.fits (end_word.add (.const 64)).poly
  refine ⟨i,?_⟩
  intro V E _ _ G pos w wide
  have fit := hi (Fixed.dimensions G pos) w wide
  obtain ⟨_,ptr,_⟩ := Fixed.parameters_eq G pos
  rw [endBank,addr,ptr,Fixed.retained] at fit
  exact fit

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Accelerated.Compile
