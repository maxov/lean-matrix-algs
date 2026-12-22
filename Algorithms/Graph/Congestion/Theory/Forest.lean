import Algorithms.Graph.Congestion.Theory.Peel

/-! Rooted dynamic forests oriented by a signed flow. The height
function is an acyclicity certificate and need not be stored. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset Classical Relation
variable {V E : Type} (G : Network V E) (f : E → ℝ) (F : Finset E)

def tailAt (e : E) := if 0 < f e then G.src e else G.dst e
def headAt (e : E) := if 0 < f e then G.dst e else G.src e
def successor (u v : V) := ∃ e ∈ F, G.tailAt f e = u ∧ G.headAt f e = v
def root (u : V) := ∀ e ∈ F, G.tailAt f e ≠ u
abbrev follows := ReflTransGen (G.successor f F)

variable [Fintype E]

structure Forest : Prop where
  sub : F ⊆ live f
  unique : ∀ e ∈ F, ∀ i ∈ F, G.tailAt f e = G.tailAt f i → e = i
  height : ∃ h : V → ℕ, ∀ e ∈ F, h (G.headAt f e) < h (G.tailAt f e)

theorem empty_forest : G.Forest f ∅ :=
  ⟨empty_subset _,by simp,⟨fun _ => 0,by simp⟩⟩

variable {G f F} {e : E} {s t : V} {j : E → ℝ}

theorem Forest.link (h : G.Forest f F) (he : f e ≠ 0) (rt : G.root f F (G.tailAt f e))
    (dis : ¬G.follows f F (G.headAt f e) (G.tailAt f e)) :
    G.Forest f (insert e F) := by
  obtain ⟨d,dec⟩ := h.height
  let R (v) := G.follows f F v (G.tailAt f e)
  have same (i) (m : i ∈ F) : R (G.tailAt f i) ↔ R (G.headAt f i) := by
    constructor
    · intro a
      rcases a.cases_head with eq|⟨v,⟨k,mk,eq,rfl⟩,rest⟩
      · exact (rt _ m eq).elim
      rwa [h.unique _ m _ mk eq.symm]
    exact fun a => .head ⟨i,m,rfl,rfl⟩ a
  refine ⟨insert_subset ((mem_live _ _).mpr he) h.sub,?_,
    fun v => d v + if R v then d (G.headAt f e)+1 else 0,?_⟩
  · intro i hi k hk eq
    rcases mem_insert.mp hi with rfl|a <;> rcases mem_insert.mp hk with rfl|b
    · rfl
    · exact (rt _ b eq.symm).elim
    · exact (rt _ a eq).elim
    exact h.unique _ a _ b eq
  intro i hi
  rcases mem_insert.mp hi with rfl|m
  · simp only [ite_eq_right (show ¬R (G.headAt f i) from dis),ite_eq_left (show R (G.tailAt f i) from .refl)]
    omega
  simp only [same i m]
  exact Nat.add_lt_add_right (dec i m) _

omit [Fintype E] in
theorem residual_sign (pay : ∀ i, |f i - j i| + |j i| = |f i|)
    (nz : f e - j e ≠ 0) : (0 < f e - j e ↔ 0 < f e) ∧ f e ≠ 0 := by
  have h := pay e
  have := neg_le_abs (j e)
  have := le_abs_self (j e)
  rcases lt_or_gt_of_ne nz with p|p
  · rw [abs_of_neg p] at h
    have q : f e < 0 := by by_contra! q; rw [abs_of_nonneg q] at h; linarith
    simp [p.not_gt,q.not_gt,q.ne]
  rw [abs_of_pos p] at h
  have q : 0 < f e := by by_contra! q; rw [abs_of_nonpos q] at h; linarith
  simp [p,q,q.ne']

theorem live_residual (pay : ∀ i, |f i - j i| + |j i| = |f i|) :
    live (f-j) ⊆ live f := by
  intro i m
  exact (mem_live f i).mpr (residual_sign (e := i) pay ((mem_live (f-j) i).mp m)).2

theorem Forest.retain (h : G.Forest f F) (pay : ∀ i, |f i - j i| + |j i| = |f i|) :
    G.Forest (f-j) (F ∩ live (f-j)) := by
  obtain ⟨d,dec⟩ := h.height
  have eq (i) (hi : i ∈ F ∩ live (f-j)) : (0 < (f-j) i) ↔ 0 < f i :=
    (residual_sign pay ((mem_live (f-j) i).mp (mem_inter.mp hi).2)).1
  refine ⟨inter_subset_right,?_,d,?_⟩
  · intro i a k b
    simpa only [tailAt,eq i a,eq k b] using h.unique _ (mem_inter.mp a).1 _ (mem_inter.mp b).1
  intro i hi
  simpa only [tailAt,headAt,eq i hi] using dec i (mem_inter.mp hi).1

variable [DecidableEq V]

theorem Forest.path (h : G.Forest f F) (reach : G.follows f F s t) :
    ∃ A g, G.Along f s t A g ∧ live g ⊆ F := by
  obtain ⟨d,dec⟩ := h.height
  suffices ∃ A g, G.Along f s t A g ∧ live g ⊆ F ∧ ∀ v ∈ A, d t ≤ d v by
    obtain ⟨A,g,p,sub,_⟩ := this
    exact ⟨A,g,p,sub⟩
  induction reach with
  | refl => exact ⟨_,_,.start,by simp [live],by simp⟩
  | tail reach edge ih =>
    obtain ⟨i,m,rfl,rfl⟩ := edge
    obtain ⟨A,g,p,sub,small⟩ := ih
    have fresh : G.headAt f i ∉ A := fun m' => (dec i m).not_ge (small _ m')
    let k : ℝ := if 0 < f i then 1 else -1
    refine ⟨_,_,.step p i k fresh ?_,?_,?_⟩
    · have ne := (mem_live _ _).mp (h.sub m)
      rcases lt_or_gt_of_ne ne with a|a
      · exact .inr (by simp [headAt,tailAt,k,a.not_gt,a])
      exact .inl (by simp [headAt,tailAt,k,a])
    · intro e me
      by_cases ne : e = i
      · rwa [ne]
      exact sub ((mem_live _ _).mpr (by simpa [ne] using me))
    intro v mv
    rcases mem_insert.mp mv with rfl|a
    · exact le_rfl
    exact (dec i m).le.trans (small _ a)

omit [DecidableEq V] in
theorem Forest.find [Fintype V] (h : G.Forest f F) (s : V) :
    ∃ t, G.follows f F s t ∧ G.root f F t := by
  obtain ⟨d,dec⟩ := h.height
  let R := univ.filter (G.follows f F s)
  obtain ⟨t,m,least⟩ := R.exists_min_image d ⟨s,mem_filter.mpr ⟨mem_univ _,.refl⟩⟩
  have path := (mem_filter.mp m).2
  refine ⟨t,path,?_⟩
  intro i hi eq
  have next := path.tail (show G.successor f F t (G.headAt f i) from ⟨i,hi,eq,rfl⟩)
  have le := least _ (mem_filter.mpr ⟨mem_univ _,next⟩)
  rw [← eq] at le
  exact (dec i hi).not_ge le

theorem Along.outgoing {A : Finset V} {g : E → ℝ} {b r : V → ℝ}
    (path : G.Along f s t A g) (le : ∀ v, b v - r v ≤ G.net f v)
    (hb : ∀ v, 0 ≤ b v) (hs : 0 < b s) (no : ¬0 < r t) :
    ∃ i, f i ≠ 0 ∧ G.tailAt f i = t := by
  by_contra! bad
  have nonpos (i) (_ : i ∈ univ) : G.column i t * f i ≤ 0 := by
    rcases lt_trichotomy (f i) 0 with neg|z|pos
    · have ne : G.dst i ≠ t := by simpa [tailAt,neg.not_gt] using bad i neg.ne
      simp [column,ne]
      split <;> linarith
    · simp [z]
    have ne : G.src i ≠ t := by simpa [tailAt,pos] using bad i pos.ne'
    simp [column,ne]
    split <;> linarith
  have high := le t
  unfold net at high
  by_cases eq : s = t
  · rw [eq] at hs
    linarith [sum_nonpos nonpos]
  have one : ∃ i ∈ univ, G.column i t * f i < 0 := by
    cases path with
    | start => contradiction
    | @step u v B j prev i k fresh edge inst =>
      have hu : u ∈ B := by cases prev <;> simp
      have ne : u ≠ t := by grind
      refine ⟨i,mem_univ _,?_⟩
      rcases edge with ⟨a,c,_,p⟩|⟨a,c,_,p⟩ <;> simp [column,a,c,ne,p]
  linarith [sum_neg' nonpos one,hb t]

end GraphAlgorithms.Congestion.Network
