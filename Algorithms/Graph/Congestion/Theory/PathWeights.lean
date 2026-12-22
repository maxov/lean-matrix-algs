import Algorithms.Graph.DynamicForest.Theory.Edges
import Algorithms.Graph.Congestion.Theory.ForestEvents
import Algorithms.Graph.Congestion.Theory.WalkForest

/-! Identify the vertices that contribute to a signed path subtraction.
Every forest edge is addressed by its child, regardless of sign. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset Relation Classical DynamicForest
variable {V E : Type} [DecidableEq V] [Fintype E] {G : Network V E}
  {f g : E → ℝ} {A : Finset V} {F : Finset E} {s t : V} {cost : V → ℝ}

theorem Along.interval (a : G.Along f s t A g) (h : G.Forest f F) (sub : live g ⊆ F) :
    G.follows f F s t ∧ ∀ i ∈ F, g i ≠ 0 ↔
      G.follows f F s (G.tailAt f i) ∧ ¬G.follows f F t (G.tailAt f i) := by
  induction a with
  | start => exact ⟨.refl,by simp⟩
  | @step u v B j prev e k fresh edge inst ih =>
    have zero : j e = 0 := by have := prev.sign e; grind
    have ne : k ≠ 0 := by grind
    have m : e ∈ F := sub ((mem_live _ _).mpr (by simp [zero,ne]))
    have ends : G.tailAt f e = u ∧ G.headAt f e = v := by
      rcases edge with ⟨a,b,_,p⟩|⟨a,b,_,p⟩ <;>
        simp [tailAt,headAt,p,a,b]
      grind
    have ev : G.successor f F u v := ⟨e,m,ends⟩
    have old : live j ⊆ F := by
      intro i mi
      have off : i ≠ e := by rintro rfl; exact (mem_live _ _).mp mi zero
      exact sub ((mem_live _ _).mpr (by simpa [off] using (mem_live _ _).mp mi))
    obtain ⟨su,used⟩ := ih old
    refine ⟨su.tail ev,?_⟩
    intro i mi
    by_cases eq : i = e
    · subst i
      simp [zero,ne,ends.1,su,show ¬G.follows f F v u from h.rooted.no_return ev]
    have same : G.follows f F u (G.tailAt f i) ↔ G.follows f F v (G.tailAt f i) := by
      refine ⟨fun r => ?_,fun r => .head ev r⟩
      rcases r.cases_head with a|⟨y,p,r⟩
      · exact (eq (h.unique i mi e m (a.symm.trans ends.1.symm))).elim
      exact h.rooted.unique p ev ▸ r
    simp only [Pi.add_apply,ite_eq_right eq,add_zero,used i mi,same]

theorem Along.onPath (a : G.Along f s t A g) (h : G.Forest f F) (sub : live g ⊆ F)
    (rt : G.root f F t) (i : E) (m : i ∈ F) :
    g i ≠ 0 ↔ OnPath (G.successor f F) s (G.tailAt f i) := by
  rw [(a.interval h sub).2 i m]
  apply and_congr_right
  intro _
  have off : ¬G.follows f F t (G.tailAt f i) := by
    intro r
    rcases r.cases_head with eq|⟨v,⟨j,mj,a,_⟩,_⟩
    · exact rt i m eq.symm
    exact rt j mj a
  exact iff_of_true off (fun r => r _ ⟨i,m,rfl,rfl⟩)

def Tracks (G : Network V E) (f : E → ℝ) (F : Finset E) (cost : V → ℝ) :=
  ∀ i ∈ F, cost (G.tailAt f i) = |f i|

abbrev limited (k : ℝ) : Option (V × ℝ) → ℝ := RAMLib.Sequence.capBy k

omit [Fintype E] in
theorem edge_of_path {x : V} (m : OnPath (G.successor f F) s x) :
    ∃ i ∈ F, G.tailAt f i = x := by
  by_contra! bad
  exact m.2 fun _ ⟨i,mi,eq,_⟩ => bad i mi eq


theorem Along.limited_eq (a : G.Along f s t A g) (h : G.Forest f F) (sub : live g ⊆ F)
    (rt : G.root f F t) (weights : G.Tracks f F cost) {answer : Option (V × ℝ)}
    (best : Bottleneck (G.successor f F) s cost answer) (k : ℝ) :
    limited k answer = pathAmount f g k := by
  let costs := insert k ((live g).image (fun i => |f i|))
  have least (w) (m : w ∈ costs) : pathAmount f g k ≤ w := costs.min'_le w m
  have mem : pathAmount f g k ∈ costs := costs.min'_mem ⟨k,mem_insert_self _ _⟩
  have le := least _ (mem_insert_self _ _)
  apply le_antisymm
  · rcases mem_insert.mp mem with eq|m
    · rw [eq]
      cases answer with
      | none => exact le_rfl
      | some => exact min_le_left _ _
    obtain ⟨i,hi,eq⟩ := mem_image.mp m
    have on := (a.onPath h sub rt i (sub hi)).mp ((mem_live _ _).mp hi)
    cases answer with
    | none => exact (best _ on).elim
    | some z =>
      rw [← eq,← weights i (sub hi)]
      exact (min_le_right _ _).trans (best.2.2 _ on)
  cases answer with
  | none => exact le
  | some z =>
    obtain ⟨i,m,e⟩ := edge_of_path best.1
    have used := (a.onPath h sub rt i m).mpr (e.symm ▸ best.1)
    have val := weights i m
    rw [e,best.2.1] at val
    exact le_min le (val.symm ▸ least _ (mem_insert_of_mem
      (mem_image_of_mem _ ((mem_live _ _).mpr used))))

theorem Along.shift_eq (a : G.Along f s t A g) (h : G.Forest f F) (sub : live g ⊆ F)
    (rt : G.root f F t) (weights : G.Tracks f F cost) {k : ℝ} (pos : 0 < k)
    (i : E) (m : i ∈ F) :
    let q := pathAmount f g k
    shifted (G.successor f F) s cost (-q) (G.tailAt f i) = |f i - q*g i| := by
  have info := a.bottleneck (b := fun _ => k) (r := fun _ => k) pos pos
  rw [min_self] at info
  have pay := info.2.2.2.1 i
  simp only [shifted,← a.onPath h sub rt i m,weights i m]
  split
  next nz =>
    have one : |g i| = 1 := by
      rcases ((a.sign i).resolve_left nz).2.2 with ⟨eq,_⟩|⟨eq,_⟩ <;> simp [eq]
    rw [abs_mul,one,mul_one,abs_of_pos info.1] at pay
    linarith
  next z => simp [not_ne_iff.mp z]

end GraphAlgorithms.Congestion.Network
