module
public import Computation.Random.Online.Footprint

/-!
# Space across deterministic and randomized phases

Charge short deterministic blocks by their duration. For a long block
with a known write set, charge the number of distinct writable cells.
The clock always accounts for every step.
-/
@[expose] public section
noncomputable section
namespace RAMLib.Online
open Cslib GenericRAM.Algebraic Flat
variable {r pc n T B : ℕ} {s : Source} {p : Program r} {x y : Data r}
    {W : Finset ℕ} {c : CPU r} {a b : Flat.State r}

private theorem follow {j : ℕ} (go : step s p a = .next b) {z : Flat.State r}
    (path : Relation.RelatesInSteps (Move s p) a z (j+1)) :
    Relation.RelatesInSteps (Move s p) b z j := by
  obtain ⟨u,first,rest⟩ := path.succ'
  simp only [Move,go,Action.next.injEq,reduceCtorEq,false_and,exists_false,or_false] at first
  exact first.symm ▸ rest

theorem Flat.Space.prepend (go : Path s p a b n) (tail : Space s p b T B) :
    Space s p a (n+T) (n+B) := by
  induction go using Relation.RelatesInSteps.head_induction_on with
  | hrefl => simpa only [zero_add] using tail
  | hhead first _ ih =>
    intro j le z path
    cases j with
    | zero =>
      rw [← Relation.RelatesInSteps.zero_iff.mp path]
      exact ⟨∅,by simp,Frame.refl _⟩
    | succ j =>
      obtain ⟨U,h,f⟩ := move_space (.inl first)
      obtain ⟨V,g,k⟩ := ih j (by omega) z (follow first path)
      exact ⟨U ∪ V,(Finset.card_union_le ..).trans (by omega),by simpa using f.union k⟩

theorem Flat.Space.cpu (place : Placed s p pc (.cpu c))
    (run : GenericRAM.Exec s.width c x y n) (writes : WritesIn s.width c x ↑W)
    (tail : Space s p (pc+c.size,y) T B) : Space s p (pc,x) (n+T) (W.card+B) := by
  let P (u : Flat.State r) (t : ℕ) := ∀ j ≤ t, ∀ z, Relation.RelatesInSteps (Move s p) u z j →
    ∃ V : Finset ℕ, V.card ≤ B ∧ Frame Set.univ (↑W ∪ ↑V) u.2 z.2
  have stop : P (pc+c.size,y) T := by
    intro j le z path
    obtain ⟨V,h,f⟩ := tail j le z path
    exact ⟨V,h,f.mono (Set.Subset.refl _) Set.subset_union_right⟩
  have localStep {u v : Flat.State r} {t : ℕ} (go : step s p u = .next v)
      (fr : Frame Set.univ ↑W u.2 v.2) (rest : P v t) : P u (t+1) := by
    intro j le z path
    cases j with
    | zero =>
      rw [← Relation.RelatesInSteps.zero_iff.mp path]
      exact ⟨∅,by simp,Frame.refl _⟩
    | succ j =>
      obtain ⟨V,h,f⟩ := rest j (Nat.le_of_succ_le_succ le) z (follow go path)
      exact ⟨V,h,(fr.mono (Set.Subset.refl _) Set.subset_union_left).trans f⟩
  intro j le z path
  obtain ⟨V,h,f⟩ := place.cpuPrepend run writes P localStep stop j (by omega) z path
  exact ⟨W ∪ V,(Finset.card_union_le ..).trans (by omega),by simpa using f⟩

/-- The independent source reuses the same private cells for every request. -/
theorem Workspace.of_space (space : Space s p a T B) : Workspace s p a T (B+s.cost) := by
  obtain ⟨_,k,le,_,bound⟩ := workspace s p a 0
  exact ⟨B,k,by omega,space,bound⟩

theorem Workspace.mono {D : ℕ} (h : Workspace s p a T B) (le : B ≤ D) :
    Workspace s p a T D := by
  obtain ⟨l,k,cap,main,src⟩ := h
  exact ⟨l,k,cap.trans le,main,src⟩

end RAMLib.Online
