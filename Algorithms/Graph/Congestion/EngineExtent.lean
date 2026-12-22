import Algorithms.Graph.Congestion.EngineRaw

/-! Size of the complete list supplied to the machine, including its zero-flow workspace and all header fields. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Extractor
open Classical DynamicForest Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib.Algebraic RAMLib.Sequence RAMLib.Algebraic.PathLookup
variable {V E : Type} {w b p h j : ℕ} {G : Network V E}
    {s t u : Full} {a : Layout V} {f : E → ℝ} {F : Finset E} {D : V → V → Prop}
    {v x y : V} {i : E} {xs : List V} {es : List E} {q k : ℝ} {idx : Index V}
variable {l : LayoutData V E} {pool : Pool V E} {eng : Engine V E} {o : ℕ}
variable [Fintype V]
variable [Fintype E] {bals targets : V → ℝ}
variable {vertices : V ↪ Fin (Fintype.card V)} {edges : E ↪ Fin (Fintype.card E)}
variable [DecidableEq V]

def sparseCells (G : Network V E) (l : LayoutData V E) (b : ℕ)
    (bals targets : V → ℝ) (f : E → ℝ) :=
  Header.encode (image G l 0 0 0) l.scratch (args l b (live (0 : V → ℝ)).card)
    (limits G l bals targets f ++ recordsIn G l bals targets f)

theorem entry_eq (G : Network V E) (l : LayoutData V E) (b : ℕ)
    (bals targets : V → ℝ) (f : E → ℝ) :
    sparseEntry G l b bals targets f =
      .initList (.inl 0) (sparseCells G l b bals targets f) := rfl

omit [DecidableEq V] in
theorem workspace (vertices : V ↪ Fin (Fintype.card V)) (edges : E ↪ Fin (Fintype.card E)) :
    let n := Fintype.card V
    (layout b vertices edges).scratch =
      32*b*n + 9*n + 3*Fintype.card E + 24*b^2 + 72*b + 50 := by
  simp only [layout,span,PathNode.limit,PathNode.arena,PathStore.endLinks,Layout.buffer,
    capacity,splitCost,Split.levelCost]
  ring

theorem sparse_extent (G : Network V E) (bals targets : V → ℝ) (f : E → ℝ)
    (vertices : V ↪ Fin (Fintype.card V)) (edges : E ↪ Fin (Fintype.card E)) :
    let n := Fintype.card V + Fintype.card E
    let l := layout (pathWidth V) vertices edges
    let cells := sparseCells G l (pathWidth V) bals targets f
    cells.length = l.scratch + 17 + (recordsIn G l bals targets f).length ∧
      cells.length ≤ 208*(n+1)*(1+Nat.log2 n) := by
  let n := Fintype.card V + Fintype.card E
  let l := layout (pathWidth V) vertices edges
  let k := 1+Nat.log2 n
  have size : pathWidth V ≤ k := width_bound V E
  have fit : k ≤ n+1 := by unfold k; have := Nat.log2_le_self n; omega
  have pos : 1 ≤ k := Nat.le_add_right ..
  have num : Fintype.card V ≤ n+1 := by unfold n; omega
  have sp := workspace (b := pathWidth V) vertices edges
  change l.scratch = _ at sp
  have len := record_count G l bals targets f
  have sq : pathWidth V ^ 2 ≤ (n+1)*k := by rw [sq]; exact Nat.mul_le_mul (size.trans fit) size
  have prod := Nat.mul_le_mul num size
  rw [mul_comm (Fintype.card V)] at prod
  have base := Nat.le_mul_of_pos_right (n+1) pos
  have small := Nat.le_mul_of_pos_left k (Nat.succ_pos n)
  dsimp only
  have eq : (sparseCells G l (pathWidth V) bals targets f).length =
      l.scratch + 17 + (recordsIn G l bals targets f).length := by
    simp only [sparseCells,Header.encode,List.length_cons,List.length_append,List.length_ofFn,
      args,limits,List.length_nil]
    omega
  refine ⟨eq,eq.trans_le ?_⟩
  rw [mul_assoc 208]
  change _ ≤ 208*((n+1)*k)
  rw [mul_assoc 32] at sp
  unfold n at *
  omega

end GraphAlgorithms.Congestion.Network.Extractor
