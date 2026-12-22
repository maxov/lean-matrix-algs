import Algorithms.Graph.FairFlow.Theory.LevelTests
import Algorithms.Graph.FairFlow.Theory.Range
import Algorithms.Graph.FairFlow.Theory.Matrices

/-! A single record bound and address width for every balance game.
Repeated or empty rows are permitted when applying the resulting hierarchy. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms.Order
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {I : Type} [Fintype I] {G : Network V E} {b N : ℕ} {C : I → Finset V}

structure Dimensions (G : Network V E) (C : I → Finset V) (N : ℕ) : Prop where
  vertices : Fintype.card V ≤ N
  edges : Fintype.card E ≤ N
  rows : Fintype.card I ≤ N
  entries : testEntries C ≤ N
  pos : 0 < N

omit [DecidableEq V] in
theorem Dimensions.reindex {J : Type} [Fintype J] (d : G.Dimensions C N) (π : J ≃ I) : G.Dimensions (C ∘ π) N := by
  refine ⟨d.vertices,d.edges,(Fintype.card_congr π).trans_le d.rows,?_,d.pos⟩
  exact (π.sum_comp (fun i => (C i).card)).trans_le d.entries

theorem Ready.dimensions {U : Finset V} {c : Option Bool → V → ℝ}
    {nn : ∀ i v, v ∈ U → 0 ≤ c i v} {ps : List (V → V)} {K : ℝ}
    (h : G.Ready U c nn ps K N) :
    (G.compact U c nn).Dimensions (fun i : ↥(family U (levels id ps)) => i.val) N := by
  let F := family U (levels id ps)
  have r : F.card ≤ ∑ S ∈ F, S.card := by
    calc
      _ = ∑ _S ∈ F, 1 := by simp
      _ ≤ _ := sum_le_sum fun S m => card_pos.mpr (ne_empty_iff_nonempty.mp (mem_erase.mp m).1)
  have size := h.size
  rw [memberships_eq,levels_length,Nat.succ_mul] at size
  have tot := h.compact_family.size
  change (∑ S ∈ F, S.card) + _ ≤ _ at tot
  refine ⟨?_,by omega,?_,?_,by omega⟩
  · rw [retained_card]
    omega
  · rw [Fintype.card_coe]
    exact r.trans ((Nat.le_add_right _ _).trans tot)
  · rw [testEntries,sum_coe_sort]
    exact (Nat.le_add_right _ _).trans tot

def fairWidth (b : ℕ) := 2*b+10

theorem Input.room_with_hubs (g : G.Input b) (A : Finset V) :
    16*((b+4)*G.regionSize A+3+3*(b+1)) < 2^fairWidth b := by
  obtain ⟨n,m⟩ := g.card_bound
  have le := G.region_mono (subset_univ A)
  change G.regionSize A ≤ ∑ v, G.records v at le
  rw [G.records_total] at le
  have p := Nat.lt_two_pow_self (n := b)
  have q := Nat.one_le_pow b 2 (by decide)
  have bound := Nat.mul_le_mul (by omega : b+4 ≤ 5*2^b)
    (by omega : G.regionSize A ≤ 3*2^b)
  rw [fairWidth,pow_add,two_mul,pow_add]
  rw [show 5*2^b*(3*2^b) = 15*(2^b*2^b) by ring] at bound
  have : 1 ≤ 2^b*2^b := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have : 2^b ≤ 2^b*2^b := Nat.le_mul_of_pos_right _ q
  omega

theorem Input.room (g : G.Input b) (A : Finset V) :
    16*((b+4)*G.regionSize A+3) < 2^fairWidth b := by
  have := g.room_with_hubs A
  omega

theorem testsAt_entries (ps : List (V → V)) :
    testEntries (testsAt ps) = ps.length*Fintype.card V := by
  rw [testEntries,Fintype.sum_prod_type]
  have h (i : Fin ps.length) : ∑ v : V, (testsAt ps (i,v)).card = Fintype.card V := by
    simpa [testsAt,block] using sum_fiberwise univ (ps.get i) (fun _ => (1:ℕ))
  simp only [h,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

theorem final_dimensions (G : Network V E) {b : ℕ} {ps : List (V → V)}
    (len : memberships univ ps = (b+1)*Fintype.card V) :
    G.Dimensions (testsAt ps) ((b+4)*G.regionSize univ+3) := by
  rw [regionSize,records_total]
  rw [memberships_eq,card_univ] at len
  have q := Nat.mul_le_mul_left (b+1)
    (show Fintype.card V ≤ Fintype.card V + 2*Fintype.card E by omega)
  simp only [Nat.add_mul] at q ⊢
  refine ⟨by omega,by omega,?_,?_,by omega⟩
  · rw [Fintype.card_prod,Fintype.card_fin,len,Nat.add_mul]
    omega
  · rw [testsAt_entries,len,Nat.add_mul]
    omega

end GraphAlgorithms.Congestion.Network
