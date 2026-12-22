import Algorithms.Graph.Congestion.Theory.Progress

/-! A binary split combines two cluster labellings. Keep balance and
routing on a region local so that proofs compose recursively. -/
noncomputable section
namespace GraphAlgorithms.Congestion
open Finset
variable {V E : Type} [DecidableEq V]

def joinParts (B : Finset V) (L R : V → V) :=
  label fun v => if v ∈ B then Sum.inl (L v) else Sum.inr (R v)

theorem join_eq (B : Finset V) (L R : V → V) (v w : V) :
    joinParts B L R v = joinParts B L R w ↔
      (v ∈ B ∧ w ∈ B ∧ L v = L w) ∨ (v ∉ B ∧ w ∉ B ∧ R v = R w) := by
  by_cases h : v ∈ B <;> by_cases k : w ∈ B <;> simp [joinParts,label_eq,h,k]

def flat (v : V) := label (fun _ : V => ()) v

omit [DecidableEq V] in
theorem flat_eq (v w : V) : flat v = flat w := (label_eq _ _ _).mpr rfl

namespace Network
variable [Fintype E] (G : Network V E)

/-- The vertex budget of a part within the current recursive region. -/
def load (P : V → V) (A : Finset V) (Q : V → V) :=
  G.rootWeight (refineBy P Q) A

theorem load_flat (P : V → V) (A : Finset V) : G.load P A flat = G.rootWeight P A := by
  ext v
  simp [load,rootWeight,degree,flat,label_eq]

theorem load_join (P L R : V → V) {A B : Finset V} (sub : B ⊆ A)
    {v : V} (hv : v ∈ A) :
    G.load P A (joinParts B L R) v =
      if v ∈ B then G.load P B L v else G.load P (A \ B) R v := by
  have eq (w : V) :
      (joinParts B L R v = joinParts B L R w ∧ w ∈ A) ↔
        if v ∈ B then L v = L w ∧ w ∈ B else R v = R w ∧ w ∈ A \ B := by
    rw [join_eq]
    split <;> grind
  have changeLabel (Q : V → V) (C : Finset V) (mem : v ∈ C)
      (same : ∀ w, (joinParts B L R v = joinParts B L R w ∧ w ∈ A) ↔
        (Q v = Q w ∧ w ∈ C)) :
      G.load P A (joinParts B L R) v = G.load P C Q v := by
    apply sum_congr rfl
    intro e _
    by_cases x : G.src e = v
    · simp [refine_eq,label_eq,x,hv,mem,and_assoc,same]
    by_cases y : G.dst e = v
    · have swap := same (G.src e)
      simp [refine_eq,label_eq,y,hv,mem,and_assoc]
      grind
    simp [column,x,y]
  split
  next h => exact changeLabel L B h (fun w => by simpa [h] using eq w)
  next h => exact changeLabel R (A \ B) (mem_sdiff.mpr ⟨hv,h⟩) (fun w => by simpa [h] using eq w)

theorem degree_join (L R : V → V) {A B : Finset V} (sub : B ⊆ A) (v : V) :
    (G.induced A).degree (joinParts B L R) v =
      (G.induced A).incident B v + (G.induced B).degree L v + (G.induced (A \ B)).degree R v := by
  simp only [incident,degree,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases x : G.src e ∈ B <;> by_cases y : G.dst e ∈ B <;>
    simp [induced,column,label_eq,join_eq,x,y]
  grind

variable [Fintype V]

def LocalMix (P : V → V) (A : Finset V) (Q : V → V) (Z : Finset V) (c : ℝ) : Prop :=
  ∀ d : V → ℝ, (∀ x, ∑ v ∈ A ∩ block Q x, d v = 0) →
    (∀ v ∈ A, |d v| ≤ G.load P A Q v) →
    ∀ S : Finset V, |∑ v ∈ S ∩ A, d v| ≤ c * (G.induced Z).cut S

variable {G} {P Q L R : V → V} {A B Z : Finset V} {c k : ℝ}

theorem mix_flat {w : V → ℝ} (le : ∀ v, masked A (G.rootWeight P A) v ≤ w v)
    (mix : (G.induced Z).Mixing w c) : G.LocalMix P A flat Z c := by
  intro d bal bd S
  have sum (T : Finset V) : ∑ v ∈ T, masked A d v = ∑ v ∈ T ∩ A, d v :=
    sum_ite_mem _ _ _
  have zero : ∑ v, masked A d v = 0 := by
    rw [sum, univ_inter]
    by_cases ne : A.Nonempty
    · obtain ⟨v,_⟩ := ne
      have eq : block flat (flat v) = univ := by ext; rw [mem_block]; simp [flat,label_eq]
      simpa [eq] using bal (flat v)
    simp [not_nonempty_iff_eq_empty.mp ne]
  have bound (v : V) : |masked A d v| ≤ w v := by
    apply le_trans _ (le v)
    by_cases h : v ∈ A
    · simpa [masked,h,load_flat] using bd v h
    simp [masked,h]
  rw [← sum]
  obtain ⟨f,hf,cap⟩ := mix _ zero bound
  rw [← hf]
  exact cap.cut_le S

theorem join_balance (sub : B ⊆ A) {d : V → ℝ}
    (zero : ∀ x, ∑ v ∈ A ∩ block (joinParts B L R) x, d v = 0) :
    (∀ x, ∑ v ∈ B ∩ block L x, d v = 0) ∧
    (∀ x, ∑ v ∈ (A \ B) ∩ block R x, d v = 0) := by
  constructor
  · intro x
    by_cases h : (B ∩ block L x).Nonempty
    · obtain ⟨v,hv⟩ := h
      simp only [mem_inter,mem_block] at hv
      rw [show B ∩ block L x = A ∩ block (joinParts B L R) (joinParts B L R v) by
        ext; simp [join_eq,hv.1,hv.2]; grind]
      exact zero _
    simp [not_nonempty_iff_eq_empty.mp h]
  intro x
  by_cases h : ((A \ B) ∩ block R x).Nonempty
  · obtain ⟨v,hv⟩ := h
    simp only [mem_inter,mem_sdiff,mem_block] at hv
    rw [show (A \ B) ∩ block R x = A ∩ block (joinParts B L R) (joinParts B L R v) by
      ext; simp [join_eq,hv.1.2,hv.2]; tauto]
    exact zero _
  simp [not_nonempty_iff_eq_empty.mp h]

theorem LocalMix.combine (sub : B ⊆ A) (left : G.LocalMix P B L B c)
    (right : G.LocalMix P (A \ B) R Z k) {m : ℝ}
    (charge : ∀ S, c * (G.induced B).cut S + k * (G.induced Z).cut S ≤ m * (G.induced A).cut S) :
    G.LocalMix P A (joinParts B L R) A m := by
  intro d zero bd S
  obtain ⟨hl,hr⟩ := join_balance sub zero
  have l := left d hl (fun v hv => by simpa [G.load_join P L R sub (sub hv),hv] using bd v (sub hv)) S
  have r := right d hr (by
    intro v hv
    obtain ⟨a,b⟩ := mem_sdiff.mp hv
    simpa [G.load_join P L R sub a,b] using bd v a) S
  rw [show S ∩ A = S ∩ B ∪ S ∩ (A \ B) by ext; simp; grind,
    sum_union (by rw [disjoint_left]; grind)]
  exact (abs_add_le _ _).trans ((add_le_add l r).trans (charge S))

end Network
end GraphAlgorithms.Congestion
