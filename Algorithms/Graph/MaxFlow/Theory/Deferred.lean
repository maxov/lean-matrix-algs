import Algorithms.Graph.MaxFlow.Theory.Bisection
import Algorithms.Graph.FairFlow.Theory.Stage

/-! The RAM keeps an uncorrected lower flow and an upper separating
cut. It repairs only the final flow. Starting at the cheapest separating
test makes the balance operator valid even on closed blocks, including
when the optimum is zero. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex
open Finset
variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype I]
    {G : Network V E} {C : I → Finset V} {s t : V} {q ε η K l r : ℝ}
    {x f : E → ℝ} {y : I × Bool → ℝ} {k T L Y : ℕ} {S : Finset V}

structure Reachable (G : Network V E) (C : I → Finset V) (s t : V) (q : ℝ) : Prop where
  ne : s ≠ t
  nn : 0 ≤ q
  bound : q ≤ G.cut (G.seed C s t univ.toList)

theorem Reachable.total (h : Reachable G C s t q) : q ≤ ∑ e, G.cap e :=
  h.bound.trans (G.cut_total _)

theorem Reachable.closed (h : Reachable G C s t q) (i : I) (zero : G.cut (C i) = 0) :
    ∑ v ∈ C i, pair s t q v = 0 := by
  rw [pair_sum]
  rcases (G.seed_spec C s t h.ne).2 i with agree|cheap
  · by_cases m : s ∈ C i
    · simp [m,agree.mp m]
    simp [m,mt agree.mpr m]
  have z := h.nn.antisymm (h.bound.trans (cheap.trans zero.le))
  simp [← z]

theorem Reachable.offset_eq (h : Reachable G C s t q) :
    offset G C s t q = G.readout C (pair s t q) := by
  funext j
  unfold offset scale readout
  split
  next z => simp [h.closed _ z]
  rfl

theorem Reachable.score_eq (h : Reachable G C s t q) (hx : Box x) :
    score G C s t q x = G.readout C (pair s t q - G.net (flow G x)) := by
  funext j
  unfold score scale readout
  split
  next z =>
    have cut := (flow_bounded (G := G) hx).cut_le (C j.1)
    rw [z,mul_zero] at cut
    simp [sum_sub_distrib,h.closed _ z,abs_nonpos_iff.mp cut]
  rfl

/-- Single scalar test for the threshold. Its arguments are exactly
the two vectors used again by the rejecting prefix sweep. -/
def surplus (G : Network V E) (s t : V) (q : ℝ) (p : V → ℝ) :=
  ∑ v, p v * (G.net (G.downhill p) - pair s t q) v

theorem surplus_eq (G : Network V E) (s t : V) (q : ℝ) (p : V → ℝ) :
    surplus G s t q p = G.voltage p - (p s-p t)*q := by
  simp only [surplus,Pi.sub_apply,mul_sub,sum_sub_distrib,net_price,downhill_price,pair_price]

theorem Reachable.respond (h : Reachable G C s t q) (y : I × Bool → ℝ) :
    let p := G.prices C y
    payoff G C s t q (response G p) y = -surplus G s t q p := by
  intro p
  have resp : flow G (response G p) = G.downhill p := by
    ext e
    unfold flow response downhill
    split <;> ring
  rw [payoff,h.score_eq (response_box _ _),resp,prices_eq]
  unfold surplus
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun v _ => by simp only [Pi.sub_apply,p]; ring

theorem Reachable.accept (h : Reachable G C s t q) (ctrl : G.Controls C K)
    (hk : 1 ≤ K) (pos : 0 < ε) (hi : ε ≤ 1)
    (gap : Saddle G C s t q x y (ε/(12*K)))
    (accept : 0 ≤ surplus G s t q (G.prices C y)) :
    Candidate G s t q (ε/2) (flow G x) := by
  have value := h.respond y
  have scores := gap.scores (p := G.prices C y) (value.trans_le (neg_nonpos.mpr accept))
  rw [show ε/(12*K) = ε/2/(6*K) by rw [div_div]; ring] at scores
  exact candidate ctrl hk h.nn (by positivity) (by linarith) gap.1 scores

omit [Fintype I] in
theorem reject {p : V → ℝ} (nn : 0 ≤ q) (neg : surplus G s t q p < 0) :
    let S := (G.sweep s t p q).1
    Separates s t S ∧ G.cut S ≤ q := by
  rw [surplus_eq,sub_neg] at neg
  have cut := G.sweep_spec s t p q nn neg
  exact ⟨cut.1,cut.2.1.le⟩

structure Window (G : Network V E) (C : I → Finset V) (s t : V) (ε : ℝ)
    (k : ℕ) (l r : ℝ) (S : Finset V) (f : E → ℝ) : Prop where
  valid : Reachable G C s t r
  pos : 0 ≤ l
  le : l ≤ r
  sep : Separates s t S
  upper : G.cut S ≤ r
  lower : Candidate G s t l (ε/2) f
  width : r ≤ l + (∑ e, G.cap e)/2^k

theorem Window.start (ne : s ≠ t) (pos : 0 < ε) (G : Network V E) (C : I → Finset V) :
    let S := G.seed C s t univ.toList
    Window G C s t ε 0 0 (G.cut S) S 0 := by
  intro S
  refine ⟨⟨ne,G.cut_nonneg _,le_rfl⟩,le_rfl,G.cut_nonneg _,(G.seed_spec C s t ne).1,le_rfl,
    ⟨fun i => by simp [G.nonneg i],0,by ext; simp [pair],?_⟩,by simpa using G.cut_total S⟩
  intro i
  rw [Pi.zero_apply,abs_zero]
  exact mul_nonneg (by positivity) (G.nonneg i)

theorem Window.mid (h : Window G C s t ε k l r S f) :
    Reachable G C s t ((l+r)/2) :=
  ⟨h.valid.ne,by linarith [h.pos,h.le],le_trans (by linarith [h.le]) h.valid.bound⟩

theorem Window.left (h : Window G C s t ε k l r S f) (p : V → ℝ)
    (neg : surplus G s t ((l+r)/2) p < 0) :
    Window G C s t ε (k+1) l ((l+r)/2) (G.sweep s t p ((l+r)/2)).1 f := by
  obtain ⟨sep,cheap⟩ := reject h.mid.nn neg
  refine ⟨h.mid,h.pos,by linarith [h.le],sep,cheap,h.lower,?_⟩
  rw [pow_succ,← div_div]
  linarith [h.width]

theorem Window.right (h : Window G C s t ε k l r S f)
    (ok : Candidate G s t ((l+r)/2) (ε/2) x) :
    Window G C s t ε (k+1) ((l+r)/2) r S x := by
  refine ⟨h.valid,h.mid.nn,by linarith [h.le],h.sep,h.upper,ok,?_⟩
  rw [pow_succ,← div_div]
  linarith [h.width]

theorem Window.approx [DecidableEq E] (h : Window G C s t ε (calls L Y) l r S f)
    (ctrl : G.Controls C K) (hk : 1 ≤ K) (ratio : G.Ratio L) (wide : 4*K ≤ T)
    (pos : 0 < ε) (hi : ε ≤ 1) (inv : 1/ε ≤ Y) :
    let g := finish G C s t l (ε/2) T L f
    let value := l/(1+ε/2)
    Separates s t S ∧ G.ApproxMax s t ε value g ∧ G.cut S ≤ (1+ε)*value := by
  intro g value
  obtain ⟨bd,net⟩ := h.lower.finish_spec ctrl hk ratio wide (by positivity)
  have cert : Invariant G s t ε (calls L Y) ⟨S,l,g⟩ :=
    ⟨h.sep,h.pos,bd,net,h.upper.trans h.width⟩
  exact cert.approx ratio pos hi inv

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex
