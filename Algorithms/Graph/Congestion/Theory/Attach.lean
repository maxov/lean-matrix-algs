import Algorithms.Graph.Congestion.Theory.Fair
import Algorithms.Graph.Congestion.Theory.Stars

/-! An edge-indexed representation of an induced graph with stars.
All old vertices are kept. Those outside A are isolated. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset

variable {V E I : Type} [DecidableEq V] [DecidableEq I] (G : Network V E)
  (A : Finset V) (c : I → V → ℝ) (nn : ∀ i v, v ∈ A → 0 ≤ c i v)

def attach (nn : ∀ i v, v ∈ A → 0 ≤ c i v) : Network (V ⊕ I) (E ⊕ I × V) where
  src := Sum.elim (fun e => .inl (G.src e)) (fun p => .inr p.1)
  dst := Sum.elim (fun e => .inl (G.dst e)) (fun p => .inl p.2)
  cap := Sum.elim (G.induced A).cap (fun p => if p.2 ∈ A then c p.1 p.2 else 0)
  nonneg := by
    rintro (e|⟨i,v⟩)
    · exact (G.induced A).nonneg e
    by_cases hv : v ∈ A
    · simpa [hv] using nn i v hv
    simp [hv]

variable [Fintype V] [Fintype E] [Fintype I]

def leaves (S : Finset (V ⊕ I)) := univ.filter fun v => Sum.inl v ∈ S

omit [Fintype I] in
@[simp] theorem mem_leaves (v : V) (S : Finset (V ⊕ I)) :
    v ∈ leaves S ↔ Sum.inl v ∈ S := by simp [leaves]

theorem attach_net (j : E ⊕ I × V → ℝ) (v : V) :
    (G.attach A c nn).net j (.inl v) = (G.induced A).net (fun e => j (.inl e)) v -
      ∑ i, j (.inr (i,v)) := by
  unfold net
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [column,attach,induced,ite_mul,sub_eq_add_neg,sum_neg_distrib]

theorem attach_hub (j : E ⊕ I × V → ℝ) (i : I) :
    (G.attach A c nn).net j (.inr i) = ∑ v, j (.inr (i,v)) := by
  unfold net
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [column,attach,ite_mul,sum_ite_irrel]

theorem attach_cut (S : Finset (V ⊕ I)) :
    (G.attach A c nn).cut S = (G.induced A).cut (leaves S) +
      ∑ i, ∑ v ∈ A, if (Sum.inr i ∈ S ↔ Sum.inl v ∈ S) then 0 else c i v := by
  unfold cut
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  congr 1
  · simp [cross,attach,induced]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [← univ_inter A,← sum_ite_mem]
  apply sum_congr rfl
  intro v _
  by_cases x : Sum.inr i ∈ S <;> by_cases y : Sum.inl v ∈ S <;>
    simp [cross,attach,x,y]

theorem attach_singleton (i : I) :
    (G.attach A c nn).cut {Sum.inr i} = ∑ v ∈ A, c i v := by
  rw [attach_cut]
  have empty : leaves ({Sum.inr i} : Finset (V ⊕ I)) = ∅ := by ext; simp
  rw [empty, show (G.induced A).cut ∅ = 0 by simp [cut,cross],zero_add]
  rw [sum_eq_single i]
  · simp
  · intro j _ ne
    simp [ne]
  simp

theorem StarRoutes.attach_routes {G : Network V E} {A : Finset V} {c : I → V → ℝ}
    {d : V → ℝ} {D : I → ℝ} {k : ℝ} (h : G.StarRoutes A c d D k)
    (nn : ∀ i v, v ∈ A → 0 ≤ c i v) :
    (G.attach A c nn).Routes (Sum.elim (fun v => if v ∈ A then d v else 0) D) k := by
  obtain ⟨f,g,hf,hg,total,conserve⟩ := h
  let j : E ⊕ I × V → ℝ := Sum.elim f fun p => if p.2 ∈ A then g p.1 p.2 else 0
  refine ⟨j,funext ?_,?_⟩
  · rintro (v|i)
    · rw [attach_net]
      by_cases hv : v ∈ A
      · simpa [j,hv] using conserve v hv
      have z : (G.induced A).net f v = 0 := by
        apply sum_eq_zero
        intro e _
        by_cases both : G.src e ∈ A ∧ G.dst e ∈ A
        · have hs : G.src e ≠ v := by grind
          have ht : G.dst e ≠ v := by grind
          simp [column,induced,hs,ht]
        have ze : f e = 0 := abs_nonpos_iff.mp (by simpa [induced,both] using hf e)
        simp [ze]
      simp [j,hv,z]
    rw [attach_hub]
    simp [j,sum_ite_mem,total]
  rintro (e|⟨i,v⟩)
  · exact hf e
  by_cases hv : v ∈ A
  · simpa [j,attach,hv] using hg i v hv
  simp [j,attach,hv]

end GraphAlgorithms.Congestion.Network
