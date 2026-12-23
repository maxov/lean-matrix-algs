import Applications.Cut.Uniform.Sweep.Theory.FirstGrid

namespace UniformCut.FirstOrder
open GraphAlgorithms
open GraphAlgorithms.Sweep
open MatrixAlgorithms (Vec)
open Finset CutCertificate
noncomputable section
variable {n m : ℕ} {G : GraphAlgorithms.Graph n m} {x : Vec n} {π : Order n}
  {z : Fin n} {A r μ : ℝ} {b : Bool} {p k : ℕ} {S : Finset (Fin n)}

private theorem order_scan (A N : ℝ) (l : List SweepScan.Event) (top s z : ℝ)
    (hl : SweepScan.descending l) (upper : ∀ y ∈ l, y.key ≤ top) :
    let out := (SweepScan.scan A N l top s z).1
    out.Pairwise (· ≥ ·) ∧ ∀ r ∈ out, r ≤ top := by
  induction l generalizing top s z with
  | nil => simp [SweepScan.scan]
  | cons a l ih =>
    obtain ⟨u,h⟩ := List.pairwise_cons.mp hl
    obtain ⟨pair,bound⟩ := ih a.key (s+a.size) (z+a.cost) h u
    have le := upper a (List.mem_cons_self ..)
    simp only [SweepScan.scan]
    split
    · exact ⟨List.pairwise_cons.mpr ⟨bound,pair⟩,by
        intro r hr
        rcases List.mem_cons.mp hr with rfl|m
        · exact le
        · exact (bound r m).trans le⟩
    · exact ⟨pair,fun r hr => (bound r hr).trans le⟩

def prior (f g : Bool × ℝ) :=
  (f.1 = true ∨ g.1 = false) ∧ (f.1 = g.1 → g.2 ≤ f.2)

theorem order_events : (events G x A μ).Pairwise prior := by
  have ordered (b : Bool) :
      (SweepScan.run (List.finRange n) (List.finRange m) G.src G.dst G.weight
        (fun i => Sweep.part b (x i-μ)) A).1.Pairwise (· ≥ ·) := by
    unfold SweepScan.run
    exact (order_scan _ _ _ _ _ _ (SweepScan.ordered_desc _) (fun y hy =>
      (SweepScan.upper_bound (SweepScan.ordered_desc _) y hy).le)).1
  simp only [events,SweepScan.candidates,List.pairwise_append,List.pairwise_map]
  refine ⟨(ordered true).imp ?_,(ordered false).imp ?_,?_⟩
  · exact fun h => ⟨.inl rfl,fun _ => h⟩
  · exact fun h => ⟨.inr rfl,fun _ => h⟩
  · simp [prior]

theorem prior_earlier {c : Bool} {s : ℝ} (lt : prior (b,r) (c,s))
    (g : Gap x π k) (f : Gap x π p) (hb : b = decide (n < k+k))
    (hc : c = decide (n < p+p))
    (eq : vertices x μ b r = side π k) (eq' : vertices x μ c s = side π p) :
    Earlier n k p := by
  obtain ⟨sign,le⟩ := lt
  change b = true ∨ c = false at sign
  have sizes (same : b = c) : (side π k).card ≤ (side π p).card := by
    rw [← eq,← eq']
    apply card_le_card
    intro i hi
    rw [mem] at hi ⊢
    exact lt_of_le_of_lt (le same) (same ▸ hi)
  rw [size _ g.bounds.2.le,size _ f.bounds.2.le] at sizes
  subst b c
  simp only [decide_eq_true_eq,decide_eq_false_iff_not] at sign
  unfold Earlier
  have h := f.bounds
  split
  · rename_i hi
    have win : n < k+k := by omega
    specialize sizes (by simp [hi,win])
    rw [ite_eq_left hi,ite_eq_left win] at sizes
    omega
  · rename_i lo
    by_cases win : n < k+k
    · exact .inr win
    specialize sizes (by simp [lo,win])
    rw [ite_eq_right lo,ite_eq_right win] at sizes
    exact .inl sizes

def choose (G : GraphAlgorithms.Graph n m) (x : Vec n) (A μ : ℝ) :=
  match (events G x A μ).head? with
  | none => ∅
  | some (b,r) => vertices x μ b r

theorem same (sorted : Monotone (x ∘ π)) (hz : z.val = n / 2)
    (sel : First G x π A (n-1) p) :
    choose G x A (x (π z)) = side π p := by
  unfold choose
  cases h : events G x A (x (π z)) with
  | nil =>
    have eq : p = 0 := by
      by_contra bad
      obtain ⟨_,m,_⟩ := exists_event sorted hz (sel.valid bad)
      simp [h] at m
    simp [eq,side,pref]
  | cons a l =>
    obtain ⟨b,r⟩ := a
    have here : (b,r) ∈ events G x A (x (π z)) := by rw [h]; exact List.mem_cons_self ..
    obtain ⟨hr,good⟩ := SweepScan.sound here
    obtain ⟨k,hk,hb,eq⟩ := as_break sorted hz hr good
    obtain ⟨ne,left⟩ := sel.before k (by have := hk.1.bounds; omega) hk
    obtain ⟨s,hs,eq'⟩ := exists_event sorted hz (sel.valid ne)
    have ordered : ((b,r)::l).Pairwise prior := h ▸ order_events
    have cmp : prior (b,r) (decide (n < p+p),s) := by
      rw [h] at hs
      rcases List.mem_cons.mp hs with e|hl
      · rw [e]
        simp [prior]
      exact (List.pairwise_cons.mp ordered).1 _ hl
    have right := prior_earlier cmp hk.1 (sel.valid ne).1 hb rfl eq eq'
    rw [before_unique left right]
    exact eq

end
end UniformCut.FirstOrder
