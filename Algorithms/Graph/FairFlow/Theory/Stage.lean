import Algorithms.Graph.FairFlow.Theory.Boost

/-! Start with the cheapest separating test or the singleton source.
At each stage either the sweep improves the cut or the observed
imbalance certifies a smaller gap at a slightly lower target. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms.Order
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {I : Type} [Fintype I] (G : Network V E) (C : I → Finset V) (s t : V)

open Classical in
def seed : List I → Finset V
  | [] => {s}
  | i::is =>
    let S := seed is
    if (s ∈ C i ↔ t ∈ C i) ∨ G.cut S ≤ G.cut (C i) then S
    else if s ∈ C i then C i else (C i)ᶜ

theorem seed_spec (ne : s ≠ t) : G.Monitored C s t (G.seed C s t univ.toList) := by
  classical
  suffices ∀ l : List I, let S := G.seed C s t l
      Separates s t S ∧ ∀ i ∈ l, (s ∈ C i ↔ t ∈ C i) ∨ G.cut S ≤ G.cut (C i) by
    exact ⟨(this _).1,fun i => (this _).2 i (by simp)⟩
  intro l
  induction l with
  | nil => simp [seed,Separates,ne.symm]
  | cons i is ih =>
    dsimp only at ih ⊢
    rw [seed]
    dsimp only
    split
    next h =>
      refine ⟨ih.1,?_⟩
      intro j m
      rcases List.mem_cons.mp m with rfl|m
      · exact h
      exact ih.2 j m
    next bad =>
      have lt := lt_of_not_ge (not_or.mp bad).2
      have diff := (not_or.mp bad).1
      have p : ∀ j ∈ i::is, (s ∈ C j ↔ t ∈ C j) ∨ G.cut (C i) ≤ G.cut (C j) := by
        intro j m
        rcases List.mem_cons.mp m with rfl|m
        · exact .inr le_rfl
        exact (ih.2 j m).imp_right (le_trans lt.le)
      split
      next yes => exact ⟨⟨yes,fun m => diff (iff_of_true yes m)⟩,p⟩
      next no =>
        refine ⟨⟨mem_compl.mpr no,?_⟩,by simpa only [cut_compl] using p⟩
        exact fun m => diff (iff_of_false no (mem_compl.mp m))

def target (δ : ℝ) (n : ℕ) := max 0 (1-2*δ*n)
def allowance (n : ℕ) := (3/4:ℝ)^n * ∑ i, G.cap i

def refineCut (T : ℕ) (δ : ℝ) : ℕ → Finset V
  | 0 => G.seed C s t univ.toList
  | n+1 =>
    let S := refineCut T δ n
    let res := G.probe C s t S (target δ n) (G.allowance n/4) (le_max_left _ _) T
    res.elim id (fun _ => S)

variable {G C s t} {T N : ℕ} {δ K : ℝ}

theorem Controls.refine_spec (h : G.Controls C K) (ne : s ≠ t)
    (vol : 0 < ∑ i, G.cap i) (ht : 0 < T) (hd : 0 ≤ δ)
    (acc : 2*(1/(T:ℝ))*K ≤ δ) (room : 2*δ*N ≤ 1) :
    let S := G.refineCut C s t T δ N
    G.Monitored C s t S ∧ G.Gap S (target δ N) s t (le_max_left _ _) (G.allowance N) := by
  induction N with
  | zero =>
    refine ⟨G.seed_spec C s t ne,fun Z hz => ?_⟩
    simp only [target,allowance,Nat.cast_zero,mul_zero,sub_zero,max_eq_right zero_le_one,
      one_mul,pow_zero]
    exact (G.cut_total _).trans (le_add_of_nonneg_right (cut_nonneg _ _))
  | succ n ih =>
    push_cast at room
    have prev : 2*δ*n ≤ 1 := by linarith
    obtain ⟨ok,gap⟩ := ih prev
    let S := G.refineCut C s t T δ n
    let r := target δ n
    let r' := target δ (n+1)
    let D := G.allowance n
    have low : 0 ≤ r := le_max_left _ _
    have low' : 0 ≤ r' := le_max_left _ _
    have le : r ≤ 1 := max_le zero_le_one (sub_le_self _ (by positivity))
    have adjust : r' = r-2*δ := by
      simp only [r',r,target,Nat.cast_succ,max_eq_right (sub_nonneg.mpr prev),
        max_eq_right (sub_nonneg.mpr room)]
      ring
    have pos : 0 < D := by unfold D allowance; positivity
    have drop : G.allowance (n+1) = D-D/4 := by unfold D allowance; rw [pow_succ]; ring
    have p := probe_spec ok le low (by positivity : 0 < D/4) ht
    let res := G.probe C s t S r (D/4) low T
    change G.Monitored C s t (res.elim id (fun _ => S)) ∧
      G.Gap (res.elim id (fun _ => S)) r' s t low' (G.allowance (n+1))
    rw [drop]
    generalize he : res = a
    unfold res S at he
    rw [he] at p
    rcases a with Z|f
    · have sep : Separates s t Z := p.1
      have gain : (G.discount S r low).cut Z < r*G.cut S-D/4 := p.2
      have imp := discount_improves low le (gain.trans_le (by linarith))
      have m : G.Monitored C s t Z :=
        ⟨sep,fun i => (ok.2 i).imp_right (le_trans imp.le)⟩
      exact ⟨m,(gap.progress le_rfl le low gain).weaken low' (by linarith)⟩
    have wf : G.Within S r (D/4) low f := p.1
    have small : G.Small C (G.imbalance s t S f) (2*(1/T)) := p.2
    obtain ⟨j,eq,bd⟩ := h.route (G.imbalance_sum s t S f) small (by positivity)
    have g := wf.gap le ok.1 eq (bd.mono acc) hd low' adjust.le
    refine ⟨ok,fun Z hz => (g Z hz).trans (add_le_add_left (by linarith) _)⟩

end GraphAlgorithms.Congestion.Network
