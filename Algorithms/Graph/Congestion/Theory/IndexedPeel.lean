import Algorithms.Graph.Congestion.Theory.PathWeights
import Algorithms.Graph.Congestion.Theory.RunForest
import Algorithms.Graph.DynamicForest.Theory.Replay

/-! An indexed query gives the same root, transfer amount and residual
magnitudes as a signed query. A zero minimum identifies a child whose
edge must be removed, including when several edges tie. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset Relation Classical DynamicForest
variable {V E : Type} [DecidableEq V] [Fintype E] {G : Network V E}
  {f g : E → ℝ} {A : Finset V} {F : Finset E} {s t : V} {cost : V → ℝ}

open RAMLib.Sequence
variable [Fintype V] {D : V → V → Prop} {a : Index V} {w : ℕ}

def indexedPeel (a : Index V) (w n : ℕ) (s : V) (k : ℝ) :=
  let e := expose a.up w n a.paths s
  adjustPath e (fun m => -limited k m)

abbrev exhausted : Option (V × ℝ) → Option V := zeroKey

omit [Fintype E] [Fintype V] in
theorem zero_minimum {after : Option (V × ℝ)}
    (best : Bottleneck (G.successor f F) s cost after)
    (nonneg : ∀ i ∈ F, 0 ≤ cost (G.tailAt f i)) :
    (∀ u, exhausted after = some u →
      ∃ i ∈ F, G.tailAt f i = u ∧ cost u = 0) ∧
    (exhausted after = none → ∀ i ∈ F, OnPath (G.successor f F) s (G.tailAt f i) →
      cost (G.tailAt f i) ≠ 0) := by
  cases after with
  | none => exact ⟨by simp [exhausted,zeroKey],fun _ _ _ m => (best _ m).elim⟩
  | some z =>
    obtain ⟨i,m,e⟩ := edge_of_path best.1
    have ge : 0 ≤ z.2 := by rw [← best.2.1,← e]; exact nonneg i m
    refine ⟨?_,?_⟩
    · intro u he
      simp only [exhausted,zeroKey] at he
      split at he
      next hz =>
        obtain rfl := Option.some.inj he
        exact ⟨i,m,e,best.2.1.trans hz⟩
      contradiction
    · intro off j _ on zero
      have le := best.2.2 _ on
      have hz : z.2 = 0 := le_antisymm (le.trans_eq zero) ge
      simp [exhausted,zeroKey,hz] at off

theorem Forest.indexed_root (h : G.Forest f F)
    (valid : a.Valid (G.successor f F) D cost) (size : Fintype.card V < 2^w) (s : V) :
    (expose a.up w (Fintype.card V) a.paths s).path.last? = some (G.query f F s).1 := by
  have ok := expose_spec h.rooted valid.pref valid.paths size valid.parent s
  obtain ⟨v,last,rt⟩ := ok.root
  have pre := valid.pref.expose h.rooted s
  have reach := pre.lift (ok.record.path.before (List.mem_of_mem_head? ok.start)
    ((Rope.last_spec _).trans last))
  have query := h.query s
  have root : G.root f F v := fun i m e => rt _ ⟨i,m,e,rfl⟩
  exact last.trans (congrArg some (h.same_root reach query.1 root query.2.1))

theorem Forest.indexed_peel (h : G.Forest f F)
    (valid : a.Valid (G.successor f F) D cost) (weights : G.Tracks f F cost)
    (size : Fintype.card V < 2^w) (s : V) {k : ℝ} (pos : 0 < k) :
    let z := indexedPeel a w (Fintype.card V) s k
    let j := (G.query f F s).2
    let q := pathAmount f j k
    let g := shifted (G.successor f F) s cost (-q)
    limited k z.before = q ∧
    (Index.mk a.up z.store).Valid (G.successor f F) (access (G.successor f F) D s) g ∧
    (∀ i ∈ F, g (G.tailAt f i) = |f i - q*j i|) ∧
    (∀ u, exhausted z.after = some u → ∃ i ∈ F, G.tailAt f i = u ∧ f i - q*j i = 0) ∧
    (exhausted z.after = none → ∀ i ∈ F, f i - q*j i ≠ 0) := by
  let z := indexedPeel a w (Fintype.card V) s k
  let j := (G.query f F s).2
  let q := pathAmount f j k
  let g := shifted (G.successor f F) s cost (-q)
  have ok := expose_spec h.rooted valid.pref valid.paths size valid.parent s
  obtain ⟨before,after,cover,_⟩ := ok.adjust h.rooted valid.pref size (fun m => -limited k m)
  obtain ⟨_,rt,⟨A,path⟩,sub⟩ := h.query s
  have eq : limited k z.before = q := path.limited_eq h sub rt weights before k
  change Bottleneck _ _ (shifted _ _ _ (-limited k z.before)) z.after at after
  change Covers z.store _ (shifted _ _ _ (-limited k z.before)) at cover
  rw [eq] at after cover
  have val : ∀ i ∈ F, g (G.tailAt f i) = |f i - q*j i| :=
    fun i m => path.shift_eq h sub rt weights pos i m
  have nonneg : ∀ i ∈ F, 0 ≤ g (G.tailAt f i) :=
    fun i m => (val i m).symm ▸ abs_nonneg _
  obtain ⟨zero,done⟩ := zero_minimum after nonneg
  refine ⟨eq,⟨valid.parent,cover,valid.pref.expose h.rooted s⟩,val,?_,?_⟩
  · intro u answer
    obtain ⟨i,m,e,zero⟩ := zero u answer
    exact ⟨i,m,e,abs_eq_zero.mp ((val i m).symm.trans (e.symm ▸ zero))⟩
  · intro off i m bad
    have ne : j i ≠ 0 := by
      intro zero
      have nz := (mem_live _ _).mp (h.sub m)
      change f i - q*j i = 0 at bad
      simp [zero,nz] at bad
    exact done off i m ((path.onPath h sub rt i m).mp ne)
      ((val i m).trans (abs_eq_zero.mpr bad))

end GraphAlgorithms.Congestion.Network
