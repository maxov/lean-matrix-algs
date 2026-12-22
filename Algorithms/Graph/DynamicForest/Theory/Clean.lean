import Algorithms.Graph.DynamicForest.Theory.Drain

/-! Remove exhausted edges from a forest. Query the minimum along
a listed path. If it is zero, cut one edge and put both path fragments
back on the list. The schedule and the cuts depend on the actual
cached winners. No scan for ties is needed. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest
open Finset Relation Classical
variable {V : Type} {p : V → V → Prop} {s t u v x y : V}
  {D L : V → V → Prop} {xs ys zs : List V}

structure Cleaned (V : Type) where
  index : Index V
  removed : List V
  queries : ℕ
  splices : ℕ

namespace Cleaned

def skip (k : ℕ) (z : Cleaned V) : Cleaned V :=
  {z with queries := z.queries+1, splices := k+z.splices}

def cut (u : V) (k : ℕ) (z : Cleaned V) : Cleaned V :=
  {z with removed := u::z.removed, queries := z.queries+1, splices := k+z.splices}

end Cleaned

def clean (w n : ℕ) : ℕ → Index V → List V → Cleaned V
  | 0,a,_ => ⟨a,[],0,0⟩
  | _+1,a,[] => ⟨a,[],0,0⟩
  | k+1,a,s::xs =>
    let e := a.view w n s
    let b := a.drained e 0
    match zeroChild a.up ((drain e 0).before) with
    | none => (clean w n k b xs).skip e.splices
    | some (u,v) =>
      let (c,j) := b.change w n (.cut u v)
      (clean w n k c (v::s::xs)).cut u (e.splices+j)

variable [Fintype V] {a : Index V} {f : V → ℝ} {w : ℕ}

structure Cleared (p D : V → V → Prop) (f : V → ℝ) (w : ℕ) (xs : List V)
    (z : Cleaned V) : Prop where
  exactCuts : ∀ u, u ∈ z.removed ↔ Dead p f u
  unique : z.removed.Nodup
  count : z.removed.length = (zeros p f).card
  queries : z.queries = xs.length + 2*z.removed.length
  state : ∃ L, z.index.Valid (Survive p f) L f ∧
    z.splices + potential (Survive p f) L ≤
      potential p D + (z.queries+z.removed.length)*(1+3*w)

theorem no_pending (ok : a.Valid p D f) (done : Pending p f []) :
    Cleared p D f w [] ⟨a,[],0,0⟩ := by
  have none (u) : ¬Dead p f u := fun m => by simpa using done m
  have eq : zeros p f = ∅ := by ext; simp [zeros,none]
  refine ⟨by simp [none],by simp,by simp [eq],rfl,D,?_⟩
  rw [done.finished]
  simpa using ok

theorem clean_spec (size : Fintype.card V < 2^w) (h : Rooted p)
    (ok : a.Valid p D f) (pos : Nonnegative p f) (cover : Pending p f xs)
    (k : ℕ) (fuel : xs.length + 2*(zeros p f).card ≤ k) :
    Cleared p D f w xs (clean w (Fintype.card V) k a xs) := by
  induction k generalizing p D a xs with
  | zero =>
    have eq : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    exact no_pending ok cover
  | succ k ih =>
    cases xs with
    | nil => exact no_pending ok cover
    | cons s xs =>
      obtain ⟨ready,best,cost⟩ := ok.inspect h size pos s
      have pick := zeroChild_spec best ok.parent pos
      rw [clean]
      dsimp only
      simp only [List.length_cons] at fuel
      cases eq : zeroChild a.up ((drain (a.view w (Fintype.card V) s) 0).before) with
      | none =>
        rw [eq] at pick
        have ans := ih h ready pos (cover.skip pick) (by omega)
        obtain ⟨L,val,pay⟩ := ans.state
        refine ⟨ans.exactCuts,ans.unique,ans.count,?_,L,val,?_⟩
        · simp only [Cleaned.skip,List.length_cons,ans.queries]; omega
        simp only [Cleaned.skip,Nat.add_mul,one_mul]
        simp only [Nat.add_mul] at pay
        omega
      | some pair =>
        obtain ⟨u,v⟩ := pair
        dsimp only
        rw [eq] at pick
        obtain ⟨edge,zero⟩ := pick
        have step := detach h edge
        have dec := step.zeros_eq zero
        obtain ⟨next,fee⟩ := ready.cut step size
        have positive : Nonnegative ((Event.cut u v).next p) f :=
          fun _ _ m => pos (step.old m)
        have ans := ih step.before next positive (cover.cut step)
          (by simp only [List.length_cons]; omega)
        obtain ⟨L,val,pay⟩ := ans.state
        rw [step.survive zero] at val pay
        refine ⟨?_,?_,?_,?_,L,val,?_⟩
        · intro x
          rw [Cleaned.cut,List.mem_cons,ans.exactCuts]
          constructor
          · rintro (rfl|⟨z,y,ey⟩)
            · exact ⟨zero,v,edge⟩
            exact ⟨z,y,step.old ey⟩
          rintro ⟨z,y,ey⟩
          rcases (step.edit _ _).mp ey with m|m
          · exact .inr ⟨z,y,m⟩
          exact .inl m.1
        · exact List.nodup_cons.mpr ⟨fun m => by
            obtain ⟨_,y,bad⟩ := (ans.exactCuts u).mp m
            exact step.root y bad,ans.unique⟩
        · simp only [Cleaned.cut,List.length_cons,ans.count,dec]
        · simp only [Cleaned.cut,List.length_cons,ans.queries]; omega
        · simp only [Cleaned.cut,List.length_cons,Nat.add_mul,one_mul]
          simp only [Nat.add_mul] at pay
          omega

theorem clean_path (size : Fintype.card V < 2^w) (h : Rooted p)
    (ok : a.Valid p D f) (pos : Nonnegative p f) (cover : Pending p f [s]) :
    Cleared p D f w [s] (clean w (Fintype.card V) (1 + 2*Fintype.card V) a [s]) :=
  clean_spec size h ok pos cover _ (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (card_le_univ _)))

end GraphAlgorithms.DynamicForest
