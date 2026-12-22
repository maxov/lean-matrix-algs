import Algorithms.Graph.Congestion.Theory.Trimming

/-! LRW Claim 5.15. Charge a split by comparing the two ends of each
cut edge. This is the cut form of sending a unit of capacity to the
surviving side and then using the delivery flow twice. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset

variable {V E : Type} [DecidableEq V] [Fintype E] (G : Network V E)

theorem cut_induced_mono {A B : Finset V} (sub : B ⊆ A) (S : Finset V) :
    (G.induced B).cut S ≤ (G.induced A).cut S := by
  rw [← G.induced_inter sub,← induced_cut_eq]
  exact induced_cut _ _ _

theorem cut_mono (B S : Finset V) : (G.induced B).cut S ≤ G.cut S := by
  rw [← induced_cut_eq]
  exact induced_cut _ _ _

theorem split_charge (A B S : Finset V) :
    (∑ v ∈ S, (G.induced A).incident B v) + 4 * (G.induced (A \ B)).cut S ≤
      2 * (∑ v ∈ S ∩ (A \ B), (G.induced A).incident B v) + 4 * (G.induced A).cut S := by
  rw [incident,degree_sum,degree_sum,cut,cut,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have nn := G.nonneg e
  by_cases both : G.src e ∈ A ∧ G.dst e ∈ A
  · obtain ⟨x,y⟩ := both
    by_cases a : G.src e ∈ B <;> by_cases b : G.dst e ∈ B <;>
      simp [label_eq,induced,cross,x,y,a,b] <;> split_ifs <;> norm_num <;> linarith
  have bad : ¬(G.src e ∈ A \ B ∧ G.dst e ∈ A \ B) := by grind
  simp only [mem_sdiff] at bad
  simp [induced,both,bad]

def volume (P : V → V) (A S : Finset V) := ∑ v ∈ S ∩ A, G.rootWeight P A v

theorem volume_nonneg (P : V → V) (A S : Finset V) : 0 ≤ G.volume P A S :=
  sum_nonneg fun _ _ => G.degree_nonneg _ _

theorem split_capacity {A B : Finset V} (sub : B ⊆ A) (S : Finset V) :
    (G.induced B).cut S + (G.induced (A \ B)).cut S ≤ (G.induced A).cut S := by
  rw [cut,cut,cut,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have nn := mul_nonneg (abs_nonneg (G.cross S e)) (G.nonneg e)
  simp only [induced,cross,mem_sdiff] at *
  split_ifs <;> grind

theorem root_compare (P : V → V) {A B : Finset V} (sub : B ⊆ A) {v : V} (hv : v ∈ B) :
    G.rootWeight P B v ≤ G.rootWeight P A v + (G.induced A).incident B v := by
  have ha := sub hv
  simp only [rootWeight,incident,degree,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have nn := G.nonneg e
  by_cases x : G.src e = v <;> by_cases y : G.dst e = v <;>
    simp [induced,column,refine_eq,label_eq,x,y,ha,hv] <;> split_ifs <;> grind

theorem incident_sdiff (A B : Finset V) :
    (G.induced A).incident (A \ B) = (G.induced A).incident B := by
  ext v
  apply sum_congr rfl
  intro e _
  by_cases both : G.src e ∈ A ∧ G.dst e ∈ A
  · simp [label_eq,induced,both.1,both.2]
  simp [induced,both]

theorem split_volume (P : V → V) {A B : Finset V} (sub : B ⊆ A) (S : Finset V) :
    G.volume P B S + G.volume P (A \ B) S ≤
      G.volume P A S + ∑ v ∈ S, (G.induced A).incident B v := by
  have comp (v) (hv : v ∈ S ∩ (A \ B)) :=
    G.root_compare P (show A \ B ⊆ A from sdiff_subset) (mem_inter.mp hv).2
  rw [volume,volume]
  refine (add_le_add (sum_le_sum fun v hv => G.root_compare P sub (mem_inter.mp hv).2)
    (sum_le_sum comp)).trans ?_
  rw [G.incident_sdiff,← sum_union (by rw [disjoint_left]; grind),
    show S ∩ B ∪ S ∩ (A \ B) = S ∩ A by ext; simp; grind,sum_add_distrib]
  exact add_le_add_right (sum_le_sum_of_subset_of_nonneg inter_subset_left
    (fun _ _ _ => incident_nonneg _ _ _)) _

variable [Fintype V] {G} {P : V → V} {A B : Finset V} {φ : ℝ}

omit [Fintype V] in
theorem Delivers.charge (h : G.Delivers P A B φ) (hp : 0 ≤ φ) (S : Finset V) :
    ∑ v ∈ S, (G.induced A).incident B v ≤
      4 * (G.induced A).cut S + 48*φ * G.volume P A S := by
  have abs := Absorbs.bound h S
  simp only [masked,sum_ite_mem,← mul_sum] at abs
  have nn := sum_le_sum_of_subset_of_nonneg (f := G.rootWeight P A)
    (inter_subset_inter (Subset.refl S) (sdiff_subset (s := A) (t := B)))
    (fun v _ _ => G.degree_nonneg _ v)
  unfold volume
  linarith [G.split_charge A B S,mul_le_mul_of_nonneg_left nn (by positivity : 0 ≤ 48*φ)]

end GraphAlgorithms.Congestion.Network
