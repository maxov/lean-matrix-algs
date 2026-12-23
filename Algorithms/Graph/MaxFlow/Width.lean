import Algorithms.Graph.MaxFlow.QueryBound
import Algorithms.Graph.FairFlow.CompilerGrowth
import Algorithms.Graph.FairFlow.CompilerSize

/-!
# Width of the maximum-flow program

The hierarchy compiler changes addresses with the data dimensions and
capacity scale. Its instruction count as a list stays fixed. Even with
arbitrarily many zero-capacity input edges the address width grows only
with the scale and the bit length of the original graph dimensions.
-/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow
open MatrixAlgorithms RAMLib RAMLib.Registers RAMLib.Online RAMLib.Online.Flat
open RAMLib.Growth Traversal Regional
variable {V E : Type} [Fintype V] [Fintype E] (G : Network V E)

def codeSize :=
  let builder := Compiler.builder (Fin 0) (Finset.univ : Finset (Fin 0)) 0
  let pre := Buffer.after (prefixCode 0 0 0 0 0) (signSlots.trans (localReg 64))
  pre.size + ((finishUsing builder).size + (post 0 0 0 0 0 0 0).size)

private theorem prefix_size (n m k b r : ℕ) :
    (prefixCode n m k b r).size = (prefixCode 0 0 0 0 0).size := by
  simp only [prefixCode,Setup.prepare,Setup.prepareAt,Setup.configure,Setup.layout,Registers.size,Cslib.Program.Code.size]
  rfl

private theorem post_size (n m k b r q d : ℕ) :
    (post n m k b r q d).size = (post 0 0 0 0 0 0 0).size := by rfl

theorem code_size : (code G).size = codeSize := by
  rw [code,pipeline,← G.compiler_builder]
  simp only [codeSize,Buffer.pipeline,Buffer.after,Flat.Block.size,Registers.size,
    Cslib.Program.Code.size,finishUsing,resumeRows,Compiler.builder_size,prefix_size,post_size]

private structure Shape where
  n : ℕ
  m : ℕ
  kept : Finset (Fin m)
  b : ℕ

namespace Shape
private def size (s : Shape) := s.n+s.m+2^s.b
private abbrev Poly := Polynomial size
private abbrev Log := Logarithmic size

private theorem vertices : Poly Shape.n :=
  Polynomial.input.mono (fun x => (Nat.le_add_right x.n x.m).trans (Nat.le_add_right _ _))
private theorem edges : Poly Shape.m :=
  Polynomial.input.mono (fun x => (Nat.le_add_left x.m x.n).trans (Nat.le_add_right _ _))

private theorem scale : Log Shape.b := by
  refine ⟨1,fun x => ?_⟩
  have lower : 2^x.b ≤ size x := by unfold size; omega
  have high := lower.trans_lt (Nat.lt_log2_self (n := size x))
  rw [Nat.one_mul]
  exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp high).le

private theorem dims : Compiler.Sizes size (fun x => Fin x.n) (fun x => Fin x.m) Shape.b :=
  ⟨by simpa only [Fintype.card_fin] using vertices,by simpa only [Fintype.card_fin] using edges,
    scale.poly⟩

private def top (s : Shape) :=
  let k := Fintype.card ↥s.kept
  let r := Compiler.reserved (Fin s.n) s.kept s.b
  let q := Compiler.rows (Fin s.n) s.kept s.b
  let d := LevelOrder.records s.n k (s.b+1)
  let save := max r (max (COO.width s.m+67)
    (max (q+(s.b+1)*s.n) (Workspace.Expanded.limit (Balance.stride d) k s.n s.m)))
  max (endAt save s.n k (s.b+1)) (save+216+64*Balance.stride d)

private theorem top_poly : Poly (fun s => top s) := by
  have hn := vertices
  have hm := edges
  have hb := scale.poly
  have hk := dims.retained Shape.kept
  have hr := dims.space Shape.kept
  have hq := dims.row_base Shape.kept
  simp only [top,endAt,ownerBase,ownerSize,Workspace.Expanded.limit,Workspace.Expanded.offset,
    Workspace.Expanded.start,Balance.stride,LevelOrder.records,COO.width,COO.height,COO.weights,COO.columns]
  with_reducible repeat' first
    | assumption | apply Polynomial.const | apply Polynomial.add | apply Polynomial.mul
    | apply Polynomial.max

private theorem width : Log fun s =>
    max (inputWidth s.b s.n s.m) ((max (top s) codeSize).log2+1) := by
  have hs := (scale.mul 5).add (Logarithmic.const 23)
  have hw := (((vertices.add edges).add scale.poly).log.add (Logarithmic.const 1)).mul 8
  simp only [inputWidth,Cslib.WordRAM.logWidth,← Nat.log2_eq_log_two]
  exact ((hs.max hw).add (Logarithmic.const 1)).max
    ((top_poly.max (Polynomial.const codeSize)).log.add (Logarithmic.const 1))

end Shape

private def shape : Shape :=
  ⟨Fintype.card V,Fintype.card E,(live G.cap).map (Fintype.equivFin E).toEmbedding,G.autoBits⟩

open RAMLib.Algebraic in
private theorem top_eq : (shape G).top = limit G := by
  have count : Fintype.card ↥((live G.cap).map (Fintype.equivFin E).toEmbedding) =
      Fintype.card ↥(live G.cap) := by rw [Fintype.card_coe,Fintype.card_coe,Finset.card_map]
  rw [limit,saveBase,← G.compiler_storage,← G.compiler_rows]
  simp only [Shape.top,shape,Compiler.reserved,Compiler.storage,Compiler.limit,Compiler.prune,
    Compiler.arena,Compiler.region,Compiler.proposal,Compiler.transfer,Compiler.rows,Compiler.table,
    Compiler.history,forestSpace,initialLayout,Extractor.layout,Extractor.width,Extractor.span,
    PathStore.endLinks,PathNode.limit,PathLookup.Layout.buffer,PathNode.arena,pathWidth,count,
    Fintype.card_fin]

/-- A single multiplier suffices for all finite vertex and edge types,
including parallel edges, loops and zero-capacity edges. There is no
dependence on the inverse accuracy in the address width. -/
theorem logarithmic_width :
    ∃ c : ℕ, ∀ {V E : Type} [Fintype V] [Fintype E] (G : Network V E),
      wordWidth G ≤ c*((Fintype.card V+Fintype.card E+2^G.autoBits).log2+1) := by
  obtain ⟨c,h⟩ := Shape.width
  refine ⟨c,?_⟩
  intro V E _ _ G
  have fit := h (shape G)
  dsimp only at fit
  rw [top_eq] at fit
  rw [wordWidth,code_size]
  exact fit

end GraphAlgorithms.Congestion.Network.MaxFlow
