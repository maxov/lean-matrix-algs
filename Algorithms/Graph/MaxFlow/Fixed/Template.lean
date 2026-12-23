import Algorithms.Graph.MaxFlow.Fixed.Solve
import Algorithms.Graph.FairFlow.Parameters.Builder

/-!
# Compile all size-dependent literals in the deterministic continuation

A retained subset indexes each reference program. Only its cardinality,
the original edge and vertex counts and the measured scale are supplied
to the RAM.
-/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.Fixed
open MatrixAlgorithms MatrixAlgorithms.Workspace RAMLib RAMLib.Algebraic RAMLib.Parameters
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

structure Dimensions where
  n : ℕ
  m : ℕ
  kept : Finset (Fin m)
  b : ℕ
  pos : 0 < n

namespace Dimensions
variable (d : Dimensions)

def k := Fintype.card ↥d.kept
def size := d.n+d.m+2^d.b
def bank : Context Dimensions 4 := ⟨size,fun d => ![d.m,d.n,d.k,d.b]⟩

def addr :=
  max (Compiler.reserved (Fin d.n) d.kept d.b) (max (COO.width d.m+67)
    (max (Compiler.rows (Fin d.n) d.kept d.b+(d.b+1)*d.n)
      (Expanded.limit (Balance.stride (LevelOrder.records d.n d.k (d.b+1))) d.k d.n d.m)))

def program := solve (Compiler.builder (Fin d.n) d.kept d.b) d.n d.m d.k d.b d.addr
  (Compiler.rows (Fin d.n) d.kept d.b)

open RAMLib.Growth in
theorem params : Compiler.Params bank n m b kept := by
  have hn : Polynomial size n := Polynomial.input.mono (fun d => (Nat.le_add_right d.n d.m).trans (Nat.le_add_right ..))
  have hm : Polynomial size m := Polynomial.input.mono (fun d => (Nat.le_add_left d.m d.n).trans (Nat.le_add_right ..))
  have hk : Polynomial size k :=
    hm.mono (fun d => by
      apply le_trans _ (Fintype.card_fin d.m).le
      exact Fintype.card_le_of_injective _ Subtype.val_injective)
  have hb : Polynomial size b :=
    Polynomial.input.mono (fun d => (Nat.lt_two_pow_self (n := d.b)).le.trans (Nat.le_add_left ..))
  exact ⟨Word.arg 1 hn,Word.arg 0 hm,Word.arg 2 hk,Word.arg 3 hb,pos⟩

private theorem storage : Word bank (fun d => Compiler.reserved (Fin d.n) d.kept d.b) := by
  have hn := params.vertices
  have hm := params.input
  have hk := params.edges
  have hb := params.scale
  have hs := params.scratch
  have hl := params.limit_word
  have hg := params.rounds
  simp only [Compiler.reserved,Compiler.storage,Compiler.table,signBase,signCount,depth,
    COO.width,COO.height,COO.weights,COO.columns,Fintype.card_fin]
  parameter_arith

theorem base : Word bank (fun d => d.addr) := by
  have hn := params.vertices
  have hm := params.input
  have hk : Word bank k := params.edges
  have hb := params.scale
  have hs := storage
  have hr := params.rows_word
  simp only [addr,COO.width,COO.height,COO.weights,COO.columns,Expanded.limit,Expanded.offset,
    Expanded.start,Balance.stride,LevelOrder.records]
  parameter_arith

variable {α : Type} {l : ℕ} {C : Context α l} {N M K B P Q : α → ℕ}

private theorem save_template (hn : Word C N) (hm : Word C M) (hk : Word C K)
    (hb : Word C B) (hp : Word C P) :
    Template C (fun x => saveQuery (N x) (M x) (K x) (B x) (P x)) := by
  have h := Compiler.header_code (.const 1) hb (.const 1) (.const 0) (.const 0)
  simp only [saveQuery,emitQuery,Setup.prepareAt,Setup.configure,Setup.layout,Setup.init,
    Setup.compute,Setup.measure,Setup.scales,Setup.settings,Order.orderDepth,Setup.install,
    Setup.put,transfer,copyAt,Setup.count]
  parameter_code <;> parameter_arith

private theorem post_template (hn : Word C N) (hm : Word C M) (hk : Word C K)
    (hb : Word C B) (hp : Word C P) (hq : Word C Q) :
    Template C (fun x => post (N x) (M x) (K x) (B x) (P x+3) (Q x)
      (LevelOrder.records (N x) (K x) (B x+1))) := by
  simp only [post,stage,convert,setup,loadPages,transfer,copyAt,compactSize,COO.height,
    COO.weights,COO.columns,ownerBase,ownerSize,Workspace.base,Expanded.start,
    LevelOrder.records,Balance.stride]
  parameter_code <;> parameter_arith

theorem template : Template bank (fun d => d.program) := by
  have build := params.builder_code
  have hk : Word bank k := params.edges
  have save := save_template params.vertices params.input hk params.scale base
  have call := post_template params.vertices params.input hk params.scale base params.rows_word
  simp only [program,solve,finishUsing,Traversal.resumeRows]
  parameter_code

end Dimensions

variable {V E : Type} [Fintype V] [Fintype E] (G : Network V E)
local notation "N" => Fintype.card V
local notation "A" => Fintype.card (Subtype (· ∈ live G.cap))
local notation "M" => Fintype.card E

def dimensions (pos : 0 < N) : Dimensions :=
  ⟨N,M,(live G.cap).map (Fintype.equivFin E).toEmbedding,G.autoBits,pos⟩

theorem retained (pos : 0 < N) : (dimensions G pos).k = A := by
  rw [Dimensions.k,dimensions,Fintype.card_coe,Fintype.card_coe,Finset.card_map]

open Traversal Regional Extractor in
theorem parameters_eq (pos : 0 < N) :
    let d := dimensions G pos
    Compiler.builder (Fin d.n) d.kept d.b = G.approximatorCode ∧
    d.addr = saveBase G ∧ Compiler.rows (Fin d.n) d.kept d.b = G.hierarchyBase := by
  dsimp only
  have count := retained G pos
  unfold dimensions Dimensions.k at count
  rw [saveBase,← G.compiler_storage,← G.compiler_rows,← G.compiler_builder]
  simp only [Dimensions.addr,Dimensions.k,dimensions,
    Compiler.builder,Compiler.extraction,Compiler.reserved,Compiler.storage,Compiler.limit,
    Compiler.prune,Compiler.arena,Compiler.region,Compiler.proposal,Compiler.transfer,
    Compiler.matching,Compiler.rows,Compiler.table,Compiler.history,forestSpace,
    withForest,reserveForest,initializeForest,writeEmpty,extractFlow,scanMatch,finishForest,
    useForest,readForest,sealInput,sparseTemplate,args,LayoutData.start,LayoutData.nodes,
    initialLayout,Extractor.layout,Extractor.width,Extractor.span,PathStore.endLinks,PathNode.limit,
    PathLookup.Layout.buffer,PathNode.arena,pathWidth,count,Fintype.card_fin]
  repeat' constructor

theorem program_eq (pos : 0 < N) : (dimensions G pos).program = continuation G := by
  obtain ⟨builder,ptr,rows⟩ := parameters_eq G pos
  rw [Dimensions.program,builder,ptr,rows,retained]
  rfl

end GraphAlgorithms.Congestion.Network.MaxFlow.Fixed
