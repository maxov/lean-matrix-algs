import Algorithms.Graph.Congestion.EngineLoop

/-! Place the vertex columns, three-cell edge records, and two stacks after the forest. The output has a length header. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Extractor
open Classical DynamicForest Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib.Algebraic RAMLib.Sequence RAMLib.Algebraic.PathLookup
variable {V E : Type} {w b p h j : ℕ} {G : Network V E}
    {s t u : State} {a : Layout V} {f : E → ℝ} {F : Finset E} {D : V → V → Prop}
    {v x y : V} {i : E} {xs : List V} {es : List E} {q k : ℝ} {idx : Index V}
variable {l : LayoutData V E} {pool : Pool V E} {eng : Engine V E} {o : ℕ}
variable [Fintype V]
variable [Fintype E] {bals targets : V → ℝ}
variable {vertices : V ↪ Fin (Fintype.card V)} {edges : E ↪ Fin (Fintype.card E)}

def span (a : Layout V) := a.start + 2*a.size

def layout (b : ℕ) (vertices : V ↪ Fin (Fintype.card V)) (edges : E ↪ Fin (Fintype.card E)) :
    LayoutData V E :=
  let a := PathNode.arena b vertices
  let p := PathNode.limit a b
  let first := PathStore.endLinks a p
  let second := first + span a
  let rows := second + span a
  let nodes := rows + span a
  let stack := nodes + 3*Fintype.card E
  let scratch := stack + Fintype.card V
  let answer := scratch + 1 + Fintype.card V
  ⟨a,p,first,second,rows,fun i => nodes + 3*(edges i).val,stack,scratch,answer,
    answer + 1 + Fintype.card V + 1⟩

def width (V E : Type) [Fintype V] [Fintype E] :=
  2*(1+Nat.log2 (Fintype.card V+Fintype.card E)) + 18

theorem width_bound (V E : Type) [Fintype V] [Fintype E] :
    pathWidth V ≤ 1+Nat.log2 (Fintype.card V+Fintype.card E) := by
  unfold pathWidth
  split
  · omega
  next ne =>
    have bd := (Nat.log2_lt ne).mpr
      ((Nat.le_add_right (Fintype.card V) (Fintype.card E)).trans_lt Nat.lt_log2_self)
    omega

theorem room (vertices : V ↪ Fin (Fintype.card V)) (edges : E ↪ Fin (Fintype.card E)) :
    let l := layout (pathWidth V) vertices edges
    l.output + 9*(Fintype.card V + Fintype.card E) + 20 < 2^width V E := by
  let b := 1+Nat.log2 (Fintype.card V+Fintype.card E)
  have bound : Fintype.card V+Fintype.card E < 2^b := by
    unfold b; rw [Nat.add_comm 1]; exact Nat.lt_log2_self
  have le : 2^b ≤ 2^(2*b+10) := Nat.pow_le_pow_right (by decide) (by omega)
  have fit := Spine.arena_room vertices (pathWidth_size V).le
    (show 2*pathWidth V+10 ≤ 2*b+10 by
      have := width_bound V E
      change pathWidth V ≤ b at this
      omega)
  have pos := Nat.two_pow_pos (2*b+10)
  change (layout _ _ _).output + _ + _ < 2^(2*b+18)
  rw [show 2*b+18 = 2*b+10+8 by omega,pow_add]
  simp only [layout,span,PathStore.endLinks,show (PathNode.arena (pathWidth V) vertices).size =
    Fintype.card V from rfl]
  omega

omit [Fintype V] [Fintype E] in
theorem id_lt (l : LayoutData V E) (x : V) : l.id x < span l.tree := by
  have := (l.tree.label x).isLt
  simp only [LayoutData.id,Layout.addr,span,Nat.zero_mul]
  omega

theorem space (vertices : V ↪ Fin (Fintype.card V)) (edges : E ↪ Fin (Fintype.card E)) :
    Space (width V E) (pathWidth V) (layout (pathWidth V) vertices edges) := by
  let l := layout (pathWidth V) vertices edges
  have supply : l.sources = l.start := rfl
  have sink : l.sinks = l.sources + span l.tree := rfl
  have rows : l.buckets = l.sinks + span l.tree := rfl
  have stack : l.stack = l.buckets + span l.tree + 3*Fintype.card E := rfl
  have slot (i) : l.slot i = l.buckets + span l.tree + 3*(edges i).val := rfl
  have high : l.stack ≤ l.output := by simp only [l,layout]; omega
  have fit : l.output < 2^width V E := (Nat.le_add_right ..).trans_lt
    ((Nat.le_add_right ..).trans_lt (room vertices edges))
  change Space _ _ l
  refine ⟨pathWidth_size V,by omega,?_,?_,⟨high.trans_lt fit,?_,?_,?_,?_,?_⟩,le_rfl,le_rfl,
    Nat.le_succ _,fit⟩
  · intro v
    rw [sink]; exact Nat.add_lt_add_left (id_lt l v) _
  · intro v
    rw [rows]; exact Nat.add_lt_add_left (id_lt l v) _
  · exact fun _ _ eq => l.inj (Nat.add_left_cancel eq)
  · intro v
    have := id_lt l v
    unfold LayoutData.row
    omega
  · intro i
    have := (edges i).isLt
    rw [slot]; omega
  · intro v i
    have := id_lt l v
    rw [slot]
    unfold LayoutData.row
    omega
  intro i j ne
  have ij : (edges i).val ≠ (edges j).val := fun eq => ne (edges.injective (Fin.ext eq))
  rw [slot,slot]; omega

end GraphAlgorithms.Congestion.Network.Extractor
