module
public import Algorithms.Foundations.Sequence.Writes

/-! A compositional specification for index maintenance. Logs on disjoint
payload sets can run in sequence. Pre-existing subtrees need no writes. -/
@[expose] public section
noncomputable section
namespace RAMLib.Sequence
variable {α : Type} {h k : ℕ}

namespace Guide

def Bounded (xs : List α) (us : Log α) : Prop :=
  ∀ {b : ℕ}, xs.length < 2^b → ∀ u ∈ us,
    u.level < b ∧ ∀ x d, u.parent = some (x,d) → u.level+1 < b ∧ d < 2^b

theorem Bounded.nil (xs : List α) : Bounded xs [] := by simp [Bounded]

variable [DecidableEq α] {g : Guide α} {xs ys : List α}
    {u v : Log α} {P Q : Guide α → Prop}

structure Plan (g : Guide α) (xs : List α) (u : Log α) (P : Guide α → Prop) : Prop where
  withinKeys : Within u xs
  bounded : Bounded xs u
  frame : ∀ {a b}, P a → (∀ n, ∀ x ∈ xs, b n x = a n x) → P b
  install : ∀ {a}, xs.Nodup → (∀ n, ∀ x ∈ xs, a n x = g n x) → P (run a u)

theorem Plan.done (p : Plan g xs u P) (nd : xs.Nodup) : P (run g u) :=
  p.install nd fun _ _ _ => rfl

theorem Plan.both (p : Plan g xs u P) (q : Plan g ys v Q) :
    Plan g (xs++ys) (u++v) (fun a => P a ∧ Q a) := by
  refine ⟨p.withinKeys.append q.withinKeys,?_,?_,?_⟩
  · intro b fit w hw
    rw [List.length_append] at fit
    exact (List.mem_append.mp hw).elim (p.bounded (b := b) (by omega) w)
      (q.bounded (b := b) (by omega) w)
  · intro a b ok same
    exact ⟨p.frame ok.1 fun n x hx => same n x (List.mem_append_left _ hx),
      q.frame ok.2 fun n x hx => same n x (List.mem_append_right _ hx)⟩
  intro a nd same
  obtain ⟨l,r,dis⟩ := List.nodup_append.mp nd
  rw [run_append]
  have ready := p.install (a := a) l fun n x hx => same n x (List.mem_append_left _ hx)
  refine ⟨p.frame ready ?_,q.install r ?_⟩
  · exact fun n x hx => q.withinKeys.outside (fun m => dis x hx x m rfl) _ n
  · intro n x hx
    rw [p.withinKeys.outside (fun m => dis x m x hx rfl)]
    exact same n x (List.mem_append_right _ hx)

theorem Plan.thenRun (p : Plan g xs u P) (inside : Within v xs)
    (range : Bounded xs v)
    (stable : ∀ {a b}, Q a → (∀ n, ∀ x ∈ xs, b n x = a n x) → Q b)
    (next : ∀ {a}, xs.Nodup → P a → Q (run a v)) : Plan g xs (u++v) Q := by
  refine ⟨?_,?_,stable,?_⟩
  · intro w hw
    exact (List.mem_append.mp hw).elim (p.withinKeys w) (inside w)
  · intro b fit w hw
    exact (List.mem_append.mp hw).elim (p.bounded fit w) (range fit w)
  · intro a nd same
    rw [run_append]
    exact next nd (p.install nd same)

abbrev Builds (g : Guide α) (t : Tree α h) (ws : Log α) :=
  Plan g t.keys ws (fun a => Inner a t)

theorem Inner.keep {t : Tree α h} (ok : Inner g t) : Builds g t [] :=
  ⟨by simp [Within],Bounded.nil _,fun valid same => valid.frame fun n _ => same n,
    fun _ same => ok.frame fun n _ => same n⟩

omit [DecidableEq α] in
@[simp] theorem keys_two (a b : Tree α h) : (Tree.two a b).keys = a.keys ++ b.keys := by
  simp [Tree.keys]

omit [DecidableEq α] in
@[simp] theorem keys_three (a b c : Tree α h) :
    (Tree.three a b c).keys = a.keys ++ (b.keys ++ c.keys) := by simp [Tree.keys]

theorem build_two {a b : Tree α h} (p : Builds g a u) (q : Builds g b v) :
    Builds g (.two a b) (u ++ v ++ pair a b) := by
  unfold Builds
  refine Plan.thenRun (P := fun r => Inner r a ∧ Inner r b) ?_ ?_ ?_ ?_ ?_
  · rw [keys_two]; exact p.both q
  · simp [Within,pair,a.key_mem,b.key_mem]
  · intro w fit
    have ht := Rope.height_lt (Tree.two a b) (w := w) (by
      simpa only [Tree.keys,List.length_map] using fit)
    rw [keys_two,List.length_append,Tree.keys_length] at fit
    simp [pair,ht,show h < w by omega,show a.count < 2^w by omega]
  · exact fun ok same => ok.frame fun n _ => same n
  · intro r nd ok
    rw [keys_two,List.nodup_append] at nd
    exact two ok.1 ok.2 (nd.2.2 _ a.key_mem _ b.key_mem)

theorem build_three {a b c : Tree α h} {w : Log α}
    (p : Builds g a u) (q : Builds g b v) (r : Builds g c w) :
    Builds g (.three a b c) (u ++ (v ++ w) ++ triple a b c) := by
  unfold Builds
  refine Plan.thenRun (P := fun s => Inner s a ∧ Inner s b ∧ Inner s c) ?_ ?_ ?_ ?_ ?_
  · rw [keys_three]; exact p.both (q.both r)
  · simp [Within,triple,a.key_mem,b.key_mem,c.key_mem]
  · intro w fit
    have ht := Rope.height_lt (Tree.three a b c) (w := w) (by
      simpa only [Tree.keys,List.length_map] using fit)
    simp only [keys_three,List.length_append,Tree.keys_length] at fit
    simp [triple,ht,show h < w by omega,show a.count < 2^w by omega,
      show a.count+b.count < 2^w by omega]
  · exact fun ok same => ok.frame fun n _ => same n
  · intro s nd ok
    rw [keys_three,List.nodup_append,List.nodup_append] at nd
    exact three ok.1 ok.2.1 ok.2.2
      (nd.2.2 _ a.key_mem _ (List.mem_append_left _ b.key_mem))
      (nd.2.2 _ a.key_mem _ (List.mem_append_right _ c.key_mem))
      (nd.2.1.2.2 _ b.key_mem _ c.key_mem)

end Guide
end RAMLib.Sequence
