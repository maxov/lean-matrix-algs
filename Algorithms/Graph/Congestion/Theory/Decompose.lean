import Algorithms.Graph.Congestion.Theory.Absorb

/-! Splitting a signed transshipment into source-labelled subflows.
Centering each edge interval at half its flow reduces the directed
subflow problem to undirected transshipment with vertex slack. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {G : Network V E} {b r : V → ℝ} {f : E → ℝ}

theorem subflow (eq : G.net f = b-r) (hr : ∀ v, 0 ≤ r v)
    (a : V → ℝ) (ha : ∀ v, 0 ≤ a v ∧ a v ≤ b v) :
    ∃ g s, G.net g = a-s ∧ (∀ v, 0 ≤ s v ∧ s v ≤ r v) ∧
      ∀ e, |g e| + |f e - g e| = |f e| := by
  let H : Network V E := ⟨G.src,G.dst,fun e => |f e|,fun _ => abs_nonneg _⟩
  have hf : H.Bounded f 1 := by intro e; simp [H]
  let d := fun v => 2*a v - b v
  have test (S : Finset V) : |∑ v ∈ S, d v| ≤ 1 * H.cut S + ∑ v ∈ S, r v := by
    have bd := (le_abs_self _).trans (hf.cut_le S)
    change ∑ v ∈ S, G.net f v ≤ _ at bd
    rw [eq] at bd
    simp only [Pi.sub_apply,sum_sub_distrib] at bd
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (b := ∑ v ∈ S, b v) _ (by linarith)
    exact sum_le_sum fun v _ => abs_le.mpr (by unfold d; constructor <;> linarith [ha v])
  obtain ⟨j,hj,err⟩ := H.route_slack d r hr (by norm_num) test
  let g := fun e => (1/2:ℝ) * (f+j) e
  refine ⟨g,a-G.net g,by simp,?_,?_⟩
  · intro v
    have h : |2*a v - b v - G.net j v| ≤ r v := err v
    unfold g
    rw [net_smul,net_add,eq]
    simp only [Pi.add_apply,Pi.sub_apply]
    constructor <;> linarith [abs_le.mp h]
  intro e
  have bd : |j e| ≤ |f e| := by simpa [H] using hj e
  simp only [g,Pi.add_apply]
  rw [abs_le] at bd
  by_cases p : 0 ≤ f e
  · rw [abs_of_nonneg p] at bd ⊢
    rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
    ring
  rw [abs_of_neg (lt_of_not_ge p)] at bd ⊢
  rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
  ring

theorem decompose_aux (U : Finset V) (hb : ∀ v, 0 ≤ b v) (hr : ∀ v, 0 ≤ r v)
    (eq : G.net f = (fun v => if v ∈ U then b v else 0) - r) :
    ∃ (j : V → E → ℝ) (M : V → V → ℝ), (∀ u v, 0 ≤ M u v) ∧
      (∀ v, ∑ u ∈ U, M u v ≤ r v) ∧ (∀ e, ∑ u ∈ U, |j u e| ≤ |f e|) ∧
      ∀ u ∈ U, ∀ v, G.net (j u) v = (if u = v then b v else 0) - M u v := by
  induction U using Finset.induction_on generalizing r f with
  | empty => exact ⟨0,0,by simp,by simpa using hr,by simp,by simp⟩
  | @insert u U hu ih =>
    let a := fun v => if u = v then b v else 0
    obtain ⟨g,s,hg,hs,split⟩ := subflow eq hr a (fun v => by
      by_cases h : u = v
      · subst v; simp [a,hb]
      simp only [a,h,ite_false,le_refl,true_and]
      split <;> simp [hb])
    have rest : G.net (f-g) = (fun v => if v ∈ U then b v else 0) - (r-s) := by
      have h : G.net (f-g) + G.net g = G.net f := by rw [← net_add,sub_add_cancel]
      rw [← sub_eq_of_eq_add h.symm,eq,hg]
      ext v
      by_cases hv : u = v
      · subst v; simp [a,hu]
      simp [a,hv,Ne.symm hv]; ring
    obtain ⟨j,M,pos,cap,load,div⟩ := ih (fun v => sub_nonneg.mpr (hs v).2) rest
    refine ⟨fun x => if x = u then g else j x,fun x => if x = u then s else M x,
      fun x v => by dsimp; split; exact (hs v).1; exact pos x v,?_,?_,?_⟩
    · intro v
      dsimp only
      simp only [sum_insert hu,↓reduceIte]
      rw [sum_congr (f := fun x => (if x = u then s else M x) v)
        (g := fun x => M x v) rfl (fun x hx => by simp [ne_of_mem_of_not_mem hx hu])]
      have := cap v
      linarith
    · intro e
      dsimp only
      simp only [sum_insert hu,↓reduceIte]
      rw [sum_congr (f := fun x => |(if x = u then g else j x) e|)
        (g := fun x => |j x e|) rfl (fun x hx => by simp [ne_of_mem_of_not_mem hx hu])]
      have := load e
      rw [Pi.sub_apply] at this
      linarith [split e]
    intro x hx v
    rcases mem_insert.mp hx with rfl|h
    · simp [hg,a]
    simp [ne_of_mem_of_not_mem h hu,div x h]

end GraphAlgorithms.Congestion.Network
