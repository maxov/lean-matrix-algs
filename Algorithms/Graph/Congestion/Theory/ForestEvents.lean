import Algorithms.Graph.DynamicForest.Theory.Events
import Algorithms.Graph.Congestion.Theory.Extraction

/-! Interpret signed-forest traces in the preferred-path interface.
Simultaneous removals are expanded to single cuts in any order.
No surviving edge changes orientation after a subtraction. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset Classical
variable {V E : Type} [Fintype E]
  {G : Network V E} {f j : E → ℝ} {F T : Finset E} {e : E}
open DynamicForest

theorem Forest.rooted (h : G.Forest f F) : Rooted (G.successor f F) := by
  constructor
  · rintro _ _ _ ⟨e,he,rfl,rfl⟩ ⟨i,hi,eq,rfl⟩
    rw [h.unique i hi e he eq]
  obtain ⟨d,dec⟩ := h.height
  exact ⟨d,by rintro _ _ ⟨i,m,rfl,rfl⟩; exact dec i m⟩

theorem Forest.restrict (h : G.Forest f F) (sub : T ⊆ F) : G.Forest f T := by
  obtain ⟨d,dec⟩ := h.height
  exact ⟨sub.trans h.sub,fun i m j n => h.unique i (sub m) j (sub n),d,fun i m => dec i (sub m)⟩

theorem Forest.splice (h : G.Forest f (insert e F)) (off : e ∉ F) :
    Splice (G.successor f F) (G.successor f (insert e F)) (G.tailAt f e) (G.headAt f e) := by
  refine ⟨(h.restrict (subset_insert _ _)).rooted,h.rooted,?_,?_⟩
  · rintro _ ⟨i,m,a,_⟩
    exact off ((h.unique i (mem_insert_of_mem m) e (mem_insert_self _ _) a) ▸ m)
  intro x y
  constructor
  · rintro ⟨i,m,rfl,rfl⟩
    rcases mem_insert.mp m with eq|a
    · subst i; exact .inr ⟨rfl,rfl⟩
    exact .inl ⟨i,a,rfl,rfl⟩
  rintro (⟨i,m,rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨i,mem_insert_of_mem m,rfl,rfl⟩
  exact ⟨e,mem_insert_self _ _,rfl,rfl⟩

def cutEvent (G : Network V E) (f : E → ℝ) (e : E) :=
  Event.cut (G.tailAt f e) (G.headAt f e)

theorem Forest.cut_list (h : G.Forest f F) {xs : List E} (nd : xs.Nodup)
    (inside : xs.toFinset ⊆ F) {ops : List (Event V)}
    (rest : Legal (G.successor f (F \ xs.toFinset)) ops) :
    Legal (G.successor f F) (xs.map (G.cutEvent f) ++ ops) := by
  induction xs generalizing F with
  | nil => simpa using rest
  | cons i xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have m : i ∈ F := inside (by simp)
    have off : i ∉ F.erase i := notMem_erase _ _
    have step := Forest.splice (F := F.erase i) (by rwa [insert_erase m]) off (G := G) (f := f)
    rw [insert_erase m] at step
    rw [List.map_cons,List.cons_append]
    apply Legal.cut step
    refine ih (h.restrict (erase_subset _ _)) tail ?_ ?_
    · intro j a
      exact mem_erase.mpr ⟨by rintro rfl; exact fresh (List.mem_toFinset.mp a),
        inside (by simp [List.mem_toFinset.mp a])⟩
    have eq : F.erase i \ xs.toFinset = F \ (i::xs).toFinset := by ext; simp; grind
    rwa [eq]

def dropEvents (G : Network V E) (f : E → ℝ) (F : Finset E) (f' : E → ℝ) :=
  (F \ live f').toList.map (G.cutEvent f)

theorem Forest.drop_events (h : G.Forest f F)
    (pay : ∀ i, |f i - j i| + |j i| = |f i|) {ops : List (Event V)}
    (rest : Legal (G.successor (f-j) (F ∩ live (f-j))) ops) :
    Legal (G.successor f F) (G.dropEvents f F (f-j) ++ ops) := by
  apply h.cut_list (nodup_toList _) (by rw [toList_toFinset]; exact sdiff_subset)
  rw [toList_toFinset,sdiff_sdiff_right_self]
  have eq : G.successor f (F ∩ live (f-j)) = G.successor (f-j) (F ∩ live (f-j)) := by
    funext x y
    unfold successor
    apply propext
    apply exists_congr
    intro i
    apply and_congr_right
    intro m
    have a : 0 < (f-j) i ↔ 0 < f i :=
      (residual_sign (e := i) pay ((mem_live (f-j) i).mp (mem_inter.mp m).2)).1
    simp only [tailAt,headAt,a]
  rw [eq]
  exact rest

end GraphAlgorithms.Congestion.Network
