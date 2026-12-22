import Algorithms.Graph.Congestion.Theory.ResidualIndex
import Algorithms.Graph.DynamicForest.Theory.Assign

/-! A single indexed path subtraction and all its cuts. Both sends
and cycle cancellations use this operation. A cancellation also changes
an edge outside the forest. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset Relation Classical DynamicForest
variable {V E : Type} [DecidableEq V] [Fintype E] {G : Network V E}
  {f g : E → ℝ} {A : Finset V} {F : Finset E} {s t : V} {cost : V → ℝ}

variable [Fintype V] {D : V → V → Prop} {a : Index V} {w : ℕ} {j : E → ℝ}

structure Reduction (V : Type) where
  index : Index V
  amount : ℝ
  removed : List V
  checks : ℕ
  splices : ℕ

def subtractPath (a : Index V) (w n : ℕ) (s : V) (k : ℝ) : Reduction V :=
  let e := a.view w n s
  let z := adjustPath e (fun m => -limited k m)
  let b := clean w n (1+2*n) ⟨a.up,z.store⟩ [s]
  ⟨b.index,limited k z.before,b.removed,b.queries,e.splices+b.splices⟩

structure Indexed (G : Network V E) (f : E → ℝ) (F : Finset E)
    (a : Index V) (D : V → V → Prop) : Prop where
  holds : ∃ cost, a.Valid (G.successor f F) D cost ∧ G.Tracks f F cost

theorem Indexed.subtract (ok : G.Indexed f F a D) (h : G.Forest f F)
    (size : Fintype.card V < 2^w) (s : V) {k : ℝ} (pos : 0 < k)
    (pay : ∀ i, |f i-j i| + |j i| = |f i|)
    (same : ∀ i ∈ F, j i = pathAmount f (G.query f F s).2 k * (G.query f F s).2 i) :
    let z := subtractPath a w (Fintype.card V) s k
    let T := F ∩ live (f-j)
    z.amount = pathAmount f (G.query f F s).2 k ∧ z.removed.length = cuts F (f-j) ∧
    z.checks = 1+2*cuts F (f-j) ∧
    ∃ L, G.Indexed (f-j) T z.index L ∧
      z.splices + DynamicForest.potential (G.successor (f-j) T) L ≤
        DynamicForest.potential (G.successor f F) D + (2+3*cuts F (f-j))*(1+3*w) := by
  obtain ⟨cost,valid,weights⟩ := ok.holds
  obtain ⟨eq,state,track,_⟩ := h.indexed_peel valid weights size s pos
  let q := pathAmount f (G.query f F s).2 k
  let g := shifted (G.successor f F) s cost (-q)
  have residual : G.ResidualWeights f j F g := by
    intro i m
    rw [Pi.sub_apply,same i m]
    exact track i m
  obtain ⟨_,rt,⟨A,path⟩,sub⟩ := h.query s
  have along : ∀ i ∈ F, j i ≠ 0 → G.follows f F s (G.tailAt f i) := by
    intro i m nz
    have used : (G.query f F s).2 i ≠ 0 := fun zero => nz (by rw [same i m,zero,mul_zero])
    exact ((path.onPath h sub rt i m).mp used).1
  obtain ⟨_,_,count,checks,tracks,L,next,work⟩ := residual.clean h pay along state size
  have fee := (valid.view h.rooted size s).2.2
  refine ⟨eq,count,checks,L,⟨⟨_,next,tracks⟩⟩,?_⟩
  simp only [subtractPath,Index.view,Nat.add_mul]
  simp only [indexedPeel,Nat.add_mul] at work
  unfold Index.view at fee
  omega

omit [DecidableEq V] in
theorem Indexed.link {e : E} (ok : G.Indexed f F a D) (h : G.Forest f (insert e F))
    (off : e ∉ F) (size : Fintype.card V < 2^w) :
    let z := weightedLink a w (Fintype.card V) (G.tailAt f e) (G.headAt f e) |f e|
    ∃ L, G.Indexed f (insert e F) z.1 L ∧
      z.2 + DynamicForest.potential (G.successor f (insert e F)) L ≤
        DynamicForest.potential (G.successor f F) D + 2*(1+3*w) := by
  obtain ⟨cost,valid,weights⟩ := ok.holds
  obtain ⟨next,pay⟩ := valid.weightedLink (h.splice off) size |f e|
  refine ⟨_,⟨⟨_,next,?_⟩⟩,pay⟩
  intro i m
  rcases mem_insert.mp m with rfl|mi
  · simp
  have ne : G.tailAt f i ≠ G.tailAt f e := fun eq => off
    ((h.unique i m e (mem_insert_self _ _) eq) ▸ mi)
  simp [ne,weights i mi]

end GraphAlgorithms.Congestion.Network
