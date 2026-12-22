import Algorithms.Graph.Congestion.Theory.Attach
import Algorithms.Graph.Congestion.Theory.Region

/-! Cutting an induced network with source, sink and root stars. The
restricted flow on the sink side retains both the source contribution
and the flow entering across the cut in the original graph. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype E] (G : Network V E)

/-- Local gain in divergence when the source side of a fair cut is removed. -/
theorem gain {S W : Finset V} {f : E → ℝ} {a : ℝ}
    (fair : ∀ e, |G.cross S e| * G.cap e ≤ a * (G.cross S e * f e))
    (outside : ∀ v, v ∉ W → v ∉ S →
      ∀ e, G.src e = v ∨ G.dst e = v → G.cap e = 0 ∧ f e = 0)
    (dis : Disjoint W S) {v : V} (hv : v ∈ W) :
    G.incident S v ≤ a * ((G.induced W).net (G.restrictFlow W f) v - G.net f v) := by
  have ns := disjoint_left.mp dis hv
  rw [incident,degree,net,net,← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro e _
  have h := fair e
  have check (x : V) (hx : G.src e = x ∨ G.dst e = x) :
      (x ∈ W ∧ x ∉ S) ∨ (x ∈ S ∧ x ∉ W) ∨ (G.cap e = 0 ∧ f e = 0) := by
    by_cases hw : x ∈ W
    · exact .inl ⟨hw,disjoint_left.mp dis hw⟩
    by_cases hs : x ∈ S
    · exact .inr (.inl ⟨hs,hw⟩)
    exact .inr (.inr (outside x hw hs e hx))
  have p := check (G.src e) (.inl rfl)
  have q := check (G.dst e) (.inr rfl)
  by_cases x : G.src e = v <;> by_cases y : G.dst e = v <;>
    simp [cross,column,induced,restrictFlow,label_eq,x,y,hv,ns] at h p q ⊢
  · rcases q with ⟨w,s⟩|⟨s,w⟩|⟨z,t⟩ <;> simp_all
  rcases p with ⟨w,s⟩|⟨s,w⟩|⟨z,t⟩ <;> simp_all

abbrev source : Option Bool := some true
abbrev sink : Option Bool := some false

variable [Fintype V] {G} {U : Finset V} {c : Option Bool → V → ℝ}
  {nn : ∀ i v, v ∈ U → 0 ≤ c i v}
  {S : Finset (V ⊕ Option Bool)} {j : E ⊕ Option Bool × V → ℝ} {a : ℝ}

theorem Fair.star_bounds
    (h : (G.attach U c nn).Fair (.inr source) (.inr sink) a S j) (ha : 0 ≤ a) :
    (G.induced U).cut (leaves S) + (∑ v ∈ U \ leaves S, c source v) +
      (∑ v ∈ U ∩ leaves S, c sink v) ≤ a * ∑ v ∈ U, c source v := by
  have b := h.approx ha (T := {.inr source}) ⟨by simp, by simp [source,sink]⟩
  rw [attach_singleton,attach_cut,Fintype.sum_option,Fintype.sum_bool] at b
  have root : 0 ≤ ∑ v ∈ U,
      (if (Sum.inr none ∈ S ↔ Sum.inl v ∈ S) then 0 else c none v) :=
    sum_nonneg fun v hv => by split; exacts [le_rfl,nn _ v hv]
  have s : (∑ v ∈ U, if (Sum.inr source ∈ S ↔ Sum.inl v ∈ S) then 0 else c source v) =
      ∑ v ∈ U \ leaves S, c source v := by
    rw [show U \ leaves S = U.filter (fun v => v ∉ leaves S) by ext; simp,sum_filter]
    simp [h.sep.1]
  have t : (∑ v ∈ U, if (Sum.inr sink ∈ S ↔ Sum.inl v ∈ S) then 0 else c sink v) =
      ∑ v ∈ U ∩ leaves S, c sink v := by
    rw [← sum_ite_mem]
    simp [h.sep.2]
  rw [s,t] at b
  linarith

def starFlow (G : Network V E) (U : Finset V) (S : Finset (V ⊕ Option Bool))
    (j : E ⊕ Option Bool × V → ℝ) :=
  (G.induced U).restrictFlow (U \ leaves S) (fun e => j (.inl e))

theorem Fair.star_gain
    (h : (G.attach U c nn).Fair (.inr source) (.inr sink) a S j) (ha : 0 ≤ a) :
    let W := U \ leaves S
    let f := G.starFlow U S j
    (G.induced W).Bounded f 1 ∧ ∀ v ∈ W,
      (G.induced U).incident (leaves S) v + c source v ≤
        a * ((G.induced W).net f v + c sink v + c none v) := by
  let W := U \ leaves S
  let H := G.induced U
  let f := fun e => j (.inl e)
  have bd : H.Bounded f 1 := fun e => h.feasible (.inl e)
  have eq : H.induced W = G.induced W := G.induced_inter sdiff_subset
  have he (e : E) : |H.cross (leaves S) e| * H.cap e ≤ a*(H.cross (leaves S) e*f e) := by
    simpa [H,f,cross,attach,induced] using h.across (.inl e)
  have zero (v) (hv : v ∉ W) (hs : v ∉ leaves S) (e) (ev : H.src e = v ∨ H.dst e = v) :
      H.cap e = 0 ∧ f e = 0 := by
    have hu : v ∉ U := fun hu => hv (mem_sdiff.mpr ⟨hu,hs⟩)
    have bad : ¬ (G.src e ∈ U ∧ G.dst e ∈ U) := by
      change G.src e = v ∨ G.dst e = v at ev
      grind
    have z : H.cap e = 0 := ite_eq_right bad
    exact ⟨z,abs_nonpos_iff.mp (by simpa [z] using bd e)⟩
  refine ⟨eq ▸ bd.induced W,fun v hv => ?_⟩
  obtain ⟨hu,hs⟩ := mem_sdiff.mp hv
  have ns := mt (mem_leaves v S).mpr hs
  have localGain := H.gain he zero (disjoint_left.mpr fun _ hv => (mem_sdiff.mp hv).2) hv
  rw [eq] at localGain
  have inflow : c source v ≤ a*j (.inr (source,v)) := by
    simpa [cross,attach,hu,ns,h.sep.1] using h.across (.inr (source,v))
  have cap (i) : -(c i v) ≤ j (.inr (i,v)) := by
    apply (abs_le.mp (h.feasible (.inr (i,v)))).1.trans'
    simp [attach,hu]
  obtain ⟨q,hq⟩ := h.conserves
  have netv := congrFun hq (.inl v)
  rw [attach_net,Fintype.sum_option,Fintype.sum_bool] at netv
  simp only [pair,reduceCtorEq,ite_false,sub_zero] at netv
  change H.net f v - (j (.inr (none,v)) + (j (.inr (source,v)) + j (.inr (sink,v)))) = 0 at netv
  change H.incident _ _ + _ ≤ a * ((G.induced W).net (H.restrictFlow W f) v + c sink v + c none v)
  linarith [mul_le_mul_of_nonneg_left (cap sink) ha,
    mul_le_mul_of_nonneg_left (cap none) ha,congrArg (fun x => a*x) netv]

end GraphAlgorithms.Congestion.Network
