import Algorithms.Graph.Congestion.Theory.Core
import Algorithms.Graph.Congestion.Theory.Oracle

/-! The literal graph and family in LRW Definitions 5.3–5.4. Omit
zero-capacity edges, unused vertices, empty tests and duplicate sets. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  (G : Network V E) (U : Finset V) (c : Option Bool → V → ℝ)
  (nn : ∀ i v, v ∈ U → 0 ≤ c i v)

def retained := U.disjSum (univ : Finset (Option Bool))

omit [DecidableEq V] [Fintype V] in
theorem retained_card : Fintype.card ↥(retained U) = U.card + 3 := by
  simp [retained]

theorem attach_supported : (G.attach U c nn).Supported (retained U) := by
  rintro (e|⟨i,v⟩) h
  · by_cases m : G.src e ∈ U ∧ G.dst e ∈ U
    · simp [Network.attach,retained,m.1,m.2]
    simp [Network.attach,induced,m] at h
  by_cases m : v ∈ U
  · simp [Network.attach,retained,m]
  simp [Network.attach,m] at h

def compact := core (G.attach_supported U c nn)

def hub (i : Option Bool) : ↥(retained U) := ⟨.inr i,by simp [retained]⟩

variable (ps : List (V → V))

private def row : Option Bool ⊕ Fin ps.length × V → Finset (V ⊕ Option Bool)
  | .inl i => {.inr i}
  | .inr (k,x) => (block (ps.get k) x ∩ U).disjSum ∅

private theorem row_inside (i) : row U ps i ⊆ retained U := by
  rcases i with i|⟨k,x⟩
  · simp [row,retained]
  rintro (v|j) h <;> simp [row,retained] at h ⊢
  exact h.2

def family := (univ.image fun i => (row U ps i).subtype (· ∈ retained U)).erase ∅

private theorem sum_distinct {X Y : Type} [Fintype X] [DecidableEq Y] (f : X → Y)
    (w : Y → ℕ) : ∑ y ∈ univ.image f, w y ≤ ∑ x, w (f x) := by
  have maps : ∀ x ∈ univ, f x ∈ univ.image f := fun x hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to maps]
  apply sum_le_sum
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact single_le_sum (s := univ.filter fun i => f i = f x) (f := fun i => w (f i))
    (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hx,rfl⟩)

theorem family_size : ∑ S ∈ family U ps, S.card ≤ memberships U ps + 3 := by
  apply (sum_le_sum_of_subset (erase_subset _ _)).trans
  apply (sum_distinct _ Finset.card).trans
  have card (i) : ((row U ps i).subtype (· ∈ retained U)).card = (row U ps i).card :=
    by rw [card_subtype,filter_true_of_mem (fun _ h => row_inside U ps i h)]
  simp_rw [card]
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,memberships_eq]
  have h (P : V → V) : ∑ x, (block P x ∩ U).card = U.card := by
    simpa [memberships] using memberships_eq U [P]
  simp [row,h,add_comm]

/-- The cut tests and input size furnished to the fair solver. -/
structure CertifiedFamily (C : Finset (Finset V)) (K : ℝ) (N : ℕ) : Prop where
  size : (∑ S ∈ C, S.card) + Fintype.card E ≤ N
  routes : ∀ d : V → ℝ, (∑ v, d v) = 0 →
    (∀ S ∈ C, |∑ v ∈ S, d v| ≤ G.cut S) → G.Routes d K

private theorem leaves_cut (P : V → V) (x : V) :
    let S := block P x ∩ U
    (G.attach U c nn).cut (S.disjSum ∅) =
      (G.induced U).cut S + ∑ i, ∑ v ∈ S, c i v := by
  intro S
  have eq : leaves (S.disjSum (∅ : Finset (Option Bool))) = S := by ext; simp
  rw [attach_cut,eq]
  congr 1
  apply sum_congr rfl
  intro i _
  simp [sum_ite_mem,inter_eq_right.mpr (show S ⊆ U from inter_subset_right)]

variable {G U c nn ps} {N : ℕ} {K : ℝ}

theorem Ready.compact_family (h : G.Ready U c nn ps K N) :
    (G.compact U c nn).CertifiedFamily (family U (levels id ps)) K N := by
  constructor
  · rw [Fintype.card_coe]
    exact (Nat.add_le_add_right (family_size _ _) _).trans h.size
  intro d bal test
  let f (v : V ⊕ Option Bool) := if hv : v ∈ retained U then d ⟨v,hv⟩ else 0
  have at_mem (v : ↥(retained U)) : f v = d v := by simp [f,v.property]
  have total : (∑ v ∈ U, f (.inl v)) + ∑ i, f (.inr i) = 0 := by
    rw [← sum_disjSum]
    change ∑ v ∈ retained U, f v = 0
    rw [← sum_coe_sort]
    simp only [at_mem,bal]
  have pass (i) : |∑ v ∈ row U (levels id ps) i, f v| ≤
      (G.attach U c nn).cut (row U (levels id ps) i) := by
    let S := row U (levels id ps) i
    let T := S.subtype (· ∈ retained U)
    rw [← core_cut (G.attach_supported U c nn),
      ← sum_subtype_of_mem f (p := (· ∈ retained U)) (fun _ m => row_inside U _ i m)]
    simp only [at_mem]
    by_cases e : T = ∅
    · change |∑ v ∈ T, d v| ≤ (G.compact U c nn).cut T
      rw [e,sum_empty,abs_zero]
      apply cut_nonneg
    exact test T (mem_erase.mpr ⟨e,mem_image_of_mem _ (mem_univ i)⟩)
  have stars : G.StarTests U c (levels id ps) (fun v => f (.inl v)) (fun i => f (.inr i)) := by
    constructor
    · intro i
      simpa [row,attach_singleton] using pass (.inl i)
    intro P hp x
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hp
    have t := pass (.inr (k,x))
    simp only [row,leaves_cut,sum_disjSum,sum_empty,add_zero] at t
    exact t
  have r := (h.routes _ _ total stars).core (G.attach_supported U c nn)
  unfold compact
  convert r using 1
  funext v
  rw [← at_mem v]
  rcases v with ⟨v|i,hv⟩
  · simp [retained] at hv
    simp [masked,hv]
  rfl

/-- A fair solver can work entirely on positive graphs. The cost
hypothesis will be used only when the supplied family is certified. -/
structure PositiveRoutine where
  solve {X Y : Type} [DecidableEq X] [Fintype X] [Fintype Y] (H : Network X Y)
    (pos : ∀ e, 0 < H.cap e) (C : Finset (Finset X)) (s t : X) (ne : s ≠ t)
    (a : ℝ) (lo : 1 < a) (hi : a ≤ 2) :
    {z : Finset X × (Y → ℝ) // H.Fair s t a z.1 z.2}

  cost {X Y : Type} [DecidableEq X] [Fintype X] [Fintype Y] (H : Network X Y)
    (C : Finset (Finset X)) (s t : X) (a : ℝ) : ℕ

@[instance_reducible]
def PositiveRoutine.adapter (r : PositiveRoutine) : FairRoutine V E where
  solve G qs A c nn a lo hi := by
    by_cases gt : 1 < a
    · have ne : hub A source ≠ hub A sink := by simp [hub,source,sink]
      let answer := r.solve (G.compact A c nn) (core_pos _) (family A (levels id qs))
        _ _ ne a gt hi
      exact ⟨(answer.val.1.image Subtype.val,(G.attach A c nn).pad answer.val.2),
        Fair.pad (h := G.attach_supported A c nn) answer.property⟩
    exact referenceRoutine.solve G qs A c nn a lo hi

end GraphAlgorithms.Congestion.Network
