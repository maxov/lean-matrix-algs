import Algorithms.Graph.Congestion.Theory.IndexedPeel
import Algorithms.Graph.DynamicForest.Theory.Clean

/-! After a path update the old orientation identifies edges until
cleanup. On surviving edges this is the residual orientation as well. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset Relation Classical DynamicForest
variable {V E : Type} [Fintype E] {G : Network V E}
  {f g : E → ℝ} {A : Finset V} {F : Finset E} {s t : V} {cost : V → ℝ}

variable {j : E → ℝ}

def ResidualWeights (G : Network V E) (f j : E → ℝ) (F : Finset E) (cost : V → ℝ) :=
  ∀ i ∈ F, cost (G.tailAt f i) = |(f-j) i|

omit [Fintype E] in
theorem same_tail (G : Network V E) (pay : ∀ i, |f i-j i| + |j i| = |f i|)
    {i : E} (nz : (f-j) i ≠ 0) :
    G.tailAt (f-j) i = G.tailAt f i ∧ G.headAt (f-j) i = G.headAt f i := by
  simp only [tailAt,headAt,Pi.sub_apply,(residual_sign (e := i) pay nz).1,and_self]

omit [Fintype E] in
theorem ResidualWeights.tracks (w : G.ResidualWeights f j F cost)
    (pay : ∀ i, |f i-j i| + |j i| = |f i|) {T : Finset E} (sub : T ⊆ F)
    (liveT : ∀ i ∈ T, (f-j) i ≠ 0) : G.Tracks (f-j) T cost := by
  intro i m
  rw [(same_tail G pay (liveT i m)).1,w i (sub m)]

theorem ResidualWeights.survive (w : G.ResidualWeights f j F cost)
    (pay : ∀ i, |f i-j i| + |j i| = |f i|) :
    Survive (G.successor f F) cost = G.successor (f-j) (F ∩ live (f-j)) := by
  funext u v
  apply propext
  constructor
  · rintro ⟨⟨i,m,rfl,rfl⟩,nz⟩
    have ne : (f-j) i ≠ 0 := fun eq => nz ((w i m).trans (abs_eq_zero.mpr eq))
    exact ⟨i,mem_inter.mpr ⟨m,(mem_live _ _).mpr ne⟩,same_tail G pay ne⟩
  rintro ⟨i,m,rfl,rfl⟩
  obtain ⟨mi,livei⟩ := mem_inter.mp m
  have ne := (mem_live _ _).mp livei
  obtain ⟨l,r⟩ := same_tail G pay ne
  rw [l,r]
  exact ⟨⟨i,mi,rfl,rfl⟩,by rw [w i mi]; exact (abs_pos.mpr ne).ne'⟩

theorem ResidualWeights.pending (w : G.ResidualWeights f j F cost) (h : G.Forest f F)
    (along : ∀ i ∈ F, j i ≠ 0 → G.follows f F s (G.tailAt f i)) :
    Pending (G.successor f F) cost [s] := by
  rintro x ⟨z,y,⟨i,m,rfl,rfl⟩⟩
  refine ⟨s,by simp,along i m ?_⟩
  have zero := abs_eq_zero.mp ((w i m).symm.trans z)
  intro bad
  apply (mem_live _ _).mp (h.sub m)
  simpa [bad] using zero

variable [Fintype V] {D : V → V → Prop} {a : Index V} {b : ℕ}

theorem ResidualWeights.zero_set (w : G.ResidualWeights f j F cost) :
    zeros (G.successor f F) cost = (F \ live (f-j)).image (G.tailAt f) := by
  ext x
  rw [zeros,mem_filter,mem_image]
  constructor
  · rintro ⟨_,z,y,⟨i,m,rfl,rfl⟩⟩
    exact ⟨i,mem_sdiff.mpr ⟨m,fun nz =>
      (mem_live _ _).mp nz (abs_eq_zero.mp ((w i m).symm.trans z))⟩,rfl⟩
  rintro ⟨i,m,rfl⟩
  obtain ⟨mi,off⟩ := mem_sdiff.mp m
  have z : (f-j) i = 0 := by simpa using off
  exact ⟨mem_univ _,(w i mi).trans (abs_eq_zero.mpr z),_,i,mi,rfl,rfl⟩

theorem ResidualWeights.clean (w : G.ResidualWeights f j F cost) (h : G.Forest f F)
    (pay : ∀ i, |f i-j i| + |j i| = |f i|)
    (along : ∀ i ∈ F, j i ≠ 0 → G.follows f F s (G.tailAt f i))
    (valid : a.Valid (G.successor f F) D cost) (size : Fintype.card V < 2^b) :
    let z := DynamicForest.clean b (Fintype.card V) (1+2*Fintype.card V) a [s]
    let p := G.successor (f-j) (F ∩ live (f-j))
    z.removed.Nodup ∧ z.removed.toFinset = (F \ live (f-j)).image (G.tailAt f) ∧
    z.removed.length = cuts F (f-j) ∧ z.queries = 1+2*cuts F (f-j) ∧
    G.Tracks (f-j) (F ∩ live (f-j)) cost ∧ ∃ L, z.index.Valid p L cost ∧
      z.splices + potential p L ≤ potential (G.successor f F) D + (1+3*cuts F (f-j))*(1+3*b) := by
  have nn : Nonnegative (G.successor f F) cost := by
    rintro _ _ ⟨i,m,rfl,rfl⟩
    rw [w i m]
    exact abs_nonneg _
  have ans := clean_path size h.rooted valid nn (w.pending h along)
  have num : (zeros (G.successor f F) cost).card = cuts F (f-j) := by
    rw [w.zero_set]
    exact card_image_of_injOn fun i hi k hk => h.unique i (mem_sdiff.mp hi).1 k (mem_sdiff.mp hk).1
  obtain ⟨L,next,fee⟩ := ans.state
  rw [w.survive pay] at next fee
  have count := ans.count.trans num
  refine ⟨ans.unique,?_,count,by rw [ans.queries,count]; rfl,
    w.tracks pay inter_subset_left (fun _ m => (mem_live _ _).mp (mem_inter.mp m).2),L,next,?_⟩
  · rw [← w.zero_set]
    ext x
    rw [List.mem_toFinset,ans.exactCuts]
    simp [zeros]
  · rw [ans.queries,count,List.length_singleton,
      show 1+2*cuts F (f-j)+cuts F (f-j) = 1+3*cuts F (f-j) by omega] at fee
    exact fee

end GraphAlgorithms.Congestion.Network
