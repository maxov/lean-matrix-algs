import Algorithms.Graph.Congestion.Theory.Fair

/-! Paths following a signed flow. A positive supply can reach a sink
by a simple path, even if the flow contains cycles. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype E] (G : Network V E)

inductive Along (f : E → ℝ) (s : V) : V → Finset V → (E → ℝ) → Prop
  | start : Along f s s {s} 0
  | step {u v A g} (prev : Along f s u A g) (e : E) (k : ℝ) (fresh : v ∉ A)
      (edge : (G.src e = u ∧ G.dst e = v ∧ k = 1 ∧ 0 < f e) ∨
        (G.dst e = u ∧ G.src e = v ∧ k = -1 ∧ f e < 0)) [DecidableEq E] :
      Along f s v (insert v A) (g + fun i => if i = e then k else 0)

variable {G} {s t : V} {A : Finset V} {f g : E → ℝ}

omit [Fintype E] in
theorem Along.prefixes (h : G.Along f s t A g) {v} (hv : v ∈ A) :
    ∃ B j, G.Along f s v B j := by
  induction h with
  | start => rw [mem_singleton.mp hv]; exact ⟨_,_,.start⟩
  | step prev e k fresh edge ih =>
    rcases mem_insert.mp hv with rfl|old
    · exact ⟨_,_,.step prev e k fresh edge⟩
    exact ih old

omit [Fintype E] in
theorem Along.sign (h : G.Along f s t A g) (i : E) :
    g i = 0 ∨ (G.src i ∈ A ∧ G.dst i ∈ A ∧
      ((g i = 1 ∧ 0 < f i) ∨ (g i = -1 ∧ f i < 0))) := by
  induction h with
  | start => exact .inl rfl
  | @step u v B j prev e k fresh edge inst ih =>
    have mem : u ∈ B := by
      cases prev with
      | start => simp
      | step => simp
    by_cases he : i = e
    · subst i
      have z : j e = 0 := by grind
      right
      simp [z]
      grind
    simp only [Pi.add_apply,ite_eq_right he,add_zero]
    grind

theorem Along.divergence (h : G.Along f s t A g) : G.net g = pair s t 1 := by
  induction h with
  | start => ext v; simp [net,pair]
  | @step u v B j prev e k fresh edge inst ih =>
    rw [net_add,ih]
    ext x
    have eq : G.net (fun i => if i = e then k else 0) x = G.column e x * k := by
      simp [net,mul_ite]
    rw [Pi.add_apply,eq]
    rcases edge with ⟨a,b,rfl,_⟩|⟨a,b,rfl,_⟩ <;> simp [column,pair,a,b]

variable [Fintype V]

theorem path_to_sink {b r : V → ℝ} (le : ∀ v, b v - r v ≤ G.net f v)
    (hb : ∀ v, 0 ≤ b v) (hs : 0 < b s) :
    ∃ t A g, 0 < r t ∧ G.Along f s t A g := by
  classical
  let R := univ.filter fun v => ∃ A g, G.Along f s v A g
  have mem (v) : v ∈ R ↔ ∃ A g, G.Along f s v A g := by simp [R]
  have hit : s ∈ R := (mem s).mpr ⟨_,_,.start⟩
  have closed (i : E) : G.cross R i * f i ≤ 0 := by
    by_cases a : G.src i ∈ R <;> by_cases c : G.dst i ∈ R <;> simp [cross,a,c]
    · by_contra! pos
      obtain ⟨B,j,h⟩ := (mem _).mp a
      have fresh : G.dst i ∉ B := fun z => c ((mem _).mpr (h.prefixes z))
      exact c ((mem _).mpr ⟨_,_,.step h i 1 fresh (.inl ⟨rfl,rfl,rfl,pos⟩)⟩)
    by_contra! neg
    obtain ⟨B,j,h⟩ := (mem _).mp c
    have fresh : G.src i ∉ B := fun z => a ((mem _).mpr (h.prefixes z))
    exact a ((mem _).mpr ⟨_,_,.step h i (-1) fresh (.inr ⟨rfl,rfl,rfl,by linarith⟩)⟩)
  have ub : ∑ v ∈ R, G.net f v ≤ 0 := by rw [net_sum]; exact sum_nonpos fun i _ => closed i
  have ub := (sum_le_sum (s := R) fun v _ => le v).trans ub
  rw [sum_sub_distrib] at ub
  have bp := hs.trans_le (single_le_sum (fun v _ => hb v) hit)
  by_contra! no
  have bad : ∑ v ∈ R, r v ≤ 0 := by
    apply sum_nonpos
    intro v hv
    obtain ⟨B,j,h⟩ := (mem _).mp hv
    exact le_of_not_gt (fun z => no v B j z h)
  linarith

end GraphAlgorithms.Congestion.Network
