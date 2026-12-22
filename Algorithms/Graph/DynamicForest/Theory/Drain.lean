import Algorithms.Graph.DynamicForest.Theory.Maintain

/-! Reuse a capped subtraction for both path updates and zero searches.
For a nonnegative forest the zero budget preserves every edge weight.
The rejoined tree and its directory become the next search state. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest
open Classical RAMLib.Sequence

variable {V : Type} {p D : V → V → Prop} {s : V}
  {a : Index V} {f : V → ℝ} {w : ℕ} [Fintype V]

def drain (e : Exposure V) (k : ℝ) :=
  adjustPath e (fun m => -capBy k m)

def Index.drained (a : Index V) (e : Exposure V) (k : ℝ) : Index V :=
  ⟨a.up,(drain e k).store⟩

theorem Index.Valid.drain (ok : a.Valid p D f) (h : Rooted p)
    (size : Fintype.card V < 2^w) (s : V) (k : ℝ) :
    let e := a.view w (Fintype.card V) s
    let z := DynamicForest.drain e k
    let g := shifted p s f (-capBy k z.before)
    (a.drained e k).Valid p (access p D s) g ∧
      Bottleneck p s f z.before ∧ Bottleneck p s g z.after ∧
      e.splices + potential p (access p D s) ≤ potential p D + (1+2*w) := by
  have spec := expose_spec h ok.pref ok.paths size ok.parent s
  obtain ⟨first,last,store,_⟩ := spec.adjust h ok.pref size (fun m => -capBy k m)
  exact ⟨⟨ok.parent,store,ok.pref.expose h s⟩,first,last,(ok.view h size s).2.2⟩

theorem Index.Valid.inspect (ok : a.Valid p D f) (h : Rooted p)
    (size : Fintype.card V < 2^w) (pos : Nonnegative p f) (s : V) :
    let e := a.view w (Fintype.card V) s
    (a.drained e 0).Valid p (access p D s) f ∧
      Bottleneck p s f (DynamicForest.drain e 0).before ∧
      e.splices + potential p (access p D s) ≤ potential p D + (1+2*w) := by
  let e := a.view w (Fintype.card V) s
  obtain ⟨valid,best,_,cost⟩ := ok.drain h size s 0
  have zero : capBy 0 (DynamicForest.drain e 0).before = 0 := by
    change Bottleneck p s f (DynamicForest.drain e 0).before at best
    cases eq : (DynamicForest.drain e 0).before with
    | none => rfl
    | some v =>
      rw [eq] at best
      have edge : ∃ y, p v.1 y := by
        by_contra! off
        exact best.1.2 off
      obtain ⟨y,hy⟩ := edge
      exact min_eq_left ((pos hy).trans_eq best.2.1)
  refine ⟨?_,best,cost⟩
  change (a.drained e 0).Valid p _ (shifted p s f (-capBy 0 (DynamicForest.drain e 0).before)) at valid
  have same : shifted p s f (-capBy 0 (DynamicForest.drain e 0).before) = f := by
    funext x
    simp [shifted,zero]
  rwa [same] at valid


omit [Fintype V] in
/-- Starting with positive edges, every exhausted edge is covered by
the original search. No enumeration of the forest is needed. -/
theorem Bottleneck.residual {m : Option (V × ℝ)} (best : Bottleneck p s f m)
    (positive : ∀ ⦃x y⦄, p x y → 0 < f x) (k : ℝ) :
    let g := shifted p s f (-capBy k m)
    Nonnegative p g ∧ Pending p g [s] := by
  constructor
  · intro x y edge
    rw [shifted]
    split
    next hit =>
      cases m with
      | none => exact (best _ hit).elim
      | some pair =>
        have le := best.2.2 x hit
        change 0 ≤ f x + -min k pair.2
        exact sub_nonneg.mpr ((min_le_right ..).trans le)
    exact (positive edge).le
  rintro x ⟨zero,y,edge⟩
  refine ⟨s,by simp,?_⟩
  rw [shifted] at zero
  split at zero
  next on => exact on.1
  exact ((positive edge).ne' zero).elim

end GraphAlgorithms.DynamicForest
