import Algorithms.Graph.Congestion.Theory.Combine
import Algorithms.Graph.Congestion.Theory.Optimize

/-! LRW Claims 5.16 and 5.17. The forward invariant certifies each
recursive boundary *before* the next call. The reverse invariant adds
the contributions of the splits to the output boundary. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype E] (G : Network V E)

def Reach (P : V → V) (A : Finset V) (i : ℕ) (φ : ℝ) : Prop :=
  ∀ S : Finset V, (∑ v ∈ S, G.inside A v) ≤
    8 * i * G.cut S + 96 * φ * i * (∑ v ∈ S, G.degree P v)

def OutputBound (P : V → V) (A : Finset V) (Q : V → V) (i : ℕ) (φ : ℝ) : Prop :=
  ∀ S : Finset V, let b := ∑ v ∈ S, (G.induced A).degree Q v
    b ≤ 4 * i * (G.induced A).cut S + 48 * φ * i * (G.volume P A S + b)

theorem volume_le (P : V → V) (A S : Finset V) :
    G.volume P A S ≤ (∑ v ∈ S, G.degree P v) + ∑ v ∈ S, G.inside A v := by
  have h := sum_le_sum (s := S ∩ A) fun v _ => G.degree_refine P (label fun x => decide (x ∈ A)) v
  rw [sum_add_distrib] at h
  simp only [inside,sum_ite_mem]
  exact h.trans (add_le_add_left (sum_le_sum_of_subset_of_nonneg inter_subset_left
    (fun v _ _ => G.degree_nonneg _ _)) _)

theorem child_inside {A B : Finset V} (sub : B ⊆ A) (v : V) :
    G.inside B v ≤ G.inside A v + (G.induced A).incident B v := by
  by_cases hv : v ∈ B
  · have ha := sub hv
    rw [inside,inside,ite_eq_left hv,ite_eq_left ha]
    simp only [incident,degree,← sum_add_distrib]
    apply sum_le_sum
    intro e _
    have nn := G.nonneg e
    by_cases x : G.src e = v <;> by_cases y : G.dst e = v <;>
      simp [column,induced,label_eq,x,y,hv,ha] <;> split_ifs <;> grind
  rw [inside,ite_eq_right hv]
  apply add_nonneg _ (incident_nonneg _ _ _)
  unfold inside
  split; exacts [G.incident_nonneg _ _, le_rfl]

variable {G} {P L R : V → V} {A B : Finset V} {φ : ℝ} {i D : ℕ}

theorem Reach.child (h : G.Reach P A i φ) (hp : 0 ≤ φ)
    (room : 96*φ*i ≤ 1) (sub : B ⊆ A) (charge : ∀ S : Finset V,
      ∑ v ∈ S, (G.induced A).incident B v ≤
        4 * (G.induced A).cut S + 48*φ * G.volume P A S) :
    G.Reach P B (i+1) φ := by
  intro S
  have nn : 0 ≤ ∑ v ∈ S, G.degree P v := sum_nonneg fun v _ => G.degree_nonneg _ _
  have le := (h S).trans (add_le_add_right (mul_le_of_le_one_left nn room) _)
  have vc := mul_le_mul_of_nonneg_left (G.volume_le P A S) (show 0 ≤ 48*φ by positivity)
  have budget := mul_le_mul_of_nonneg_right room (G.cut_nonneg S)
  have step := sum_le_sum (s := S) fun v _ => G.child_inside sub v
  rw [sum_add_distrib] at step
  rw [Nat.cast_add,Nat.cast_one]
  linarith [charge S,h S,G.cut_mono A S,
    mul_le_mul_of_nonneg_left le (show 0 ≤ 48*φ by positivity)]

variable [Fintype V]

theorem Reach.flow (h : G.Reach P A i φ) (room : 96*φ*i ≤ 1) (le : i ≤ D) :
    G.BoundaryFlow P A (8*D) := by
  apply absorbs_of_cuts _ (G.degree_nonneg P) (by positivity)
  · intro S
    have nn : 0 ≤ ∑ v ∈ S, G.degree P v := sum_nonneg fun _ _ => G.degree_nonneg _ _
    apply (h S).trans
    exact add_le_add (mul_le_mul_of_nonneg_right (by gcongr) (G.cut_nonneg S))
      (mul_le_of_le_one_left nn room)
  intro v
  unfold inside
  split; exacts [G.incident_nonneg _ _,le_rfl]

omit [Fintype V] in
theorem OutputBound.flat (G : Network V E) (P : V → V) (A : Finset V) (hp : 0 ≤ φ) (i : ℕ) :
    G.OutputBound P A Congestion.flat i φ := by
  intro S
  have z (v) : (G.induced A).degree Congestion.flat v = 0 := by
    simp [degree,Congestion.flat,label_eq]
  simp only [z,sum_const_zero,add_zero]
  have := (G.induced A).cut_nonneg S
  have := G.volume_nonneg P A S
  positivity

omit [Fintype V] in
theorem OutputBound.combine (sub : B ⊆ A) (hp : 0 ≤ φ) (h : G.Delivers P A B φ)
    (l : G.OutputBound P B L i φ) (r : G.OutputBound P (A \ B) R i φ) :
    G.OutputBound P A (joinParts B L R) (i+1) φ := by
  intro S
  simp only [G.degree_join L R sub,sum_add_distrib,Nat.cast_add,Nat.cast_one]
  have sum := G.split_volume P sub S
  have ac := G.split_capacity sub S
  have bound := h.charge hp S
  have j := mul_le_mul_of_nonneg_left sum (show 0 ≤ 48*φ*i by positivity)
  have k := mul_le_mul_of_nonneg_left ac (show 0 ≤ 4*(i:ℝ) by positivity)
  have nn (C : Finset V) (Q : V → V) :
      0 ≤ 48*φ*(∑ v ∈ S, (G.induced C).degree Q v) :=
    mul_nonneg (by positivity) (sum_nonneg fun v _ => degree_nonneg _ _ _)
  have nz : 0 ≤ 48*φ*(∑ v ∈ S, (G.induced A).incident B v) := nn _ _
  have lh := l S
  have rh := r S
  dsimp only at lh rh
  linarith [nn B L, nn (A \ B) R]

theorem OutputBound.transfer {Q : V → V} (h : G.OutputBound P univ Q D φ)
    (hp : 0 ≤ φ) (room : 192*φ*D ≤ 1) : G.Transfer P Q (6*D) := by
  apply transfer_of_cuts (by positivity)
  intro S
  have eq : G.induced univ = G := by simp [induced]
  have v := G.volume_le P univ S
  have z (x : V) : G.inside univ x = 0 := by simp [inside,incident,degree,label_eq]
  simp only [z,sum_const_zero,add_zero] at v
  have b := h S
  rw [eq] at b
  dsimp only at b
  have old : 0 ≤ ∑ x ∈ S, G.degree P x := sum_nonneg fun _ _ => G.degree_nonneg _ _
  have new : 0 ≤ ∑ x ∈ S, G.degree Q x := sum_nonneg fun _ _ => G.degree_nonneg _ _
  have cap := mul_le_mul_of_nonneg_right room (add_nonneg old new)
  have le := mul_le_mul_of_nonneg_left v (show 0 ≤ 48*φ*D by positivity)
  have pos := mul_nonneg (Nat.cast_nonneg (α := ℝ) D) (G.cut_nonneg S)
  linarith

end GraphAlgorithms.Congestion.Network
