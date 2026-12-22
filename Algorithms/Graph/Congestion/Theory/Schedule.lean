import Algorithms.Graph.Congestion.Theory.Maximum

/-! Deterministic bounds on the schedule, including failed tapes.
Recursive calls on the two sides are disjoint at each depth. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset SC
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [FairRoutine V E]
  (G : Network V E) (ps : List (V → V)) (b k : ℕ)

theorem trim_subset {A R : Finset V} (sub : R ⊆ A) : G.trim ps b A R ⊆ A := by
  unfold trim
  split
  · unfold trimAt
    apply union_subset _ (inter_subset_right.trans sdiff_subset)
    rw [pruned_eq]
    exact union_subset sub inter_subset_right
  exact sub

theorem visits (n : ℕ) (A : Finset V) (t : Fin n → Draw V b k) :
    (∀ C ∈ (G.trial ps b k n A t).2, 1 ≤ G.regionSize C) ∧
    (((G.trial ps b k n A t).2.map G.regionSize).sum ≤ n * G.regionSize A) := by
  induction n generalizing A with
  | zero => simp [trial]
  | succ n ih =>
    rw [trial]
    split
    · simp
    next nz =>
      let P := last id ps
      let B := G.trim ps b A (G.sample ps b k A (t 0))
      have sub : B ⊆ A := G.trim_subset ps b sdiff_subset
      have ne : A ≠ ∅ := fun e => by simp [weight,e] at nz
      have pos : 1 ≤ G.regionSize A := (card_pos.mpr (ne_empty_iff_nonempty.mp ne)).trans_le
        ((Nat.le_add_right _ _).trans (G.induced_size A))
      obtain ⟨ml,wl⟩ := ih B (Fin.tail t)
      obtain ⟨mr,wr⟩ := ih (A \ B) (Fin.tail t)
      dsimp only
      rw [assemble]
      split
      · constructor
        · intro C m
          rcases List.mem_cons.mp m with e|m
          · exact e.symm ▸ pos
          exact (List.mem_append.mp m).elim (ml C) (mr C)
        simp only [List.map_cons,List.map_append,List.sum_cons,List.sum_append,Nat.succ_mul]
        have split : G.regionSize (A \ B) + G.regionSize B = G.regionSize A :=
          sum_sdiff (f := G.records) sub
        have eq := congrArg (n * ·) split
        rw [mul_add] at eq
        apply le_trans (Nat.add_le_add_left (Nat.add_le_add wl wr) _)
        omega
      constructor
      · intro C m
        rcases List.mem_cons.mp m with e|m
        · exact e.symm ▸ pos
        exact ml C m
      simp only [List.map_cons,List.sum_cons,Nat.succ_mul]
      exact (Nat.add_le_add_left (wl.trans (Nat.mul_le_mul_left n (G.region_mono sub))) _).trans
        (Nat.add_comm _ _).le

theorem schedule (t : Tape V b k) :
    let xs := (G.generate b k t).2
    (∀ C ∈ xs, 1 ≤ G.regionSize C) ∧
      (xs.map G.regionSize).sum ≤ b * depth b * (Fintype.card V + 2*Fintype.card E) := by
  let I (i : ℕ) (s : Record V) := (∀ C ∈ s.2, 1 ≤ G.regionSize C) ∧
    (s.2.map G.regionSize).sum ≤ i * depth b * G.regionSize univ
  have stable : ∀ i s, I i s → ∀ a, I (i+1) (G.advance b k s a) := by
    rintro i s ⟨mem,le⟩ a
    obtain ⟨m,w⟩ := G.visits s.1 b k (depth b) univ a
    refine ⟨fun C h => (List.mem_append.mp h).elim (mem C) (m C),?_⟩
    simp only [advance,List.map_append,List.sum_append,Nat.succ_mul i,add_mul]
    exact Nat.add_le_add le w
  have e : G.regionSize univ = Fintype.card V + 2*Fintype.card E := G.records_total
  have h := play_invariant stable (s := ([],[])) (i := 0) (by simp [I]) t
  simpa only [I,zero_add,e,generate] using h

theorem all_tapes_budget (t : Tape V b k) (fair localPrice : ℕ) :
    ((G.generate b k t).2.map (G.visitBudget b k fair localPrice)).sum ≤
      constructionBudget b k fair localPrice (Fintype.card V) (Fintype.card E) := by
  obtain ⟨pos,le⟩ := G.schedule b k t
  exact (sum_budget fair localPrice b k pos).trans (Nat.mul_le_mul_left _ le)

end GraphAlgorithms.Congestion.Network
