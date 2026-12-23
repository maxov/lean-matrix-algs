module

public import Algorithms.Solvers.BoxSimplex.Theory.Prox

/-! The predictor and corrector follow Jambulapati and Tian,
[Algorithms 2 and 3](https://arxiv.org/pdf/2303.15627v2#page=15).
There is a discrepancy in the printed expansion. Algorithm 4 line 17
starts the final multiplicative step from `yₜ`. Algorithm 3 line 4 and
the second optimality inequality in Lemma 7 start it from `ȳₜ`. For
distinct bases this changes the output, as `different_base` checks. We
implement the latter rule. This concerns the expansion in Algorithm 4,
and does not refute the convergence theorem. Our analysis also allows
controlled logarithmic errors in evaluating exponential factors. -/
@[expose] public section
noncomputable section
namespace RAMLib.BoxSimplex
open Entropy
variable {X Y : Type} [Fintype X] [Fintype Y]
variable (A : X → Y → ℝ) (g z : Point X Y) (E : ℝ → ℝ) (a : ℝ) (t : Y → ℝ)

def forward :=
  respond A g z (update A g z E a (respond A g z t) t)

def auxiliary := update A g z E a (forward A g z E a t) t

variable {A g z E a t} {δ : ℝ} {p u : Point X Y}

theorem different_base (norm : Columns A) (ha : 16 ≤ a)
    (hz : Valid z) (hp : Valid p) (ht : Interior t) (acc : Accurate E δ g)
    (h : t ≠ z.y) : update A g z E a p t ≠ update A g z E a p z.y :=
  tilt_ne ht.simplex hz.2.simplex (factors_pos norm ha hz hp acc) h

private theorem combine {e : ℝ} (best : Best A (g.x - rx A z) p) (hu : Feasible u)
    (hy : (g.y + ry A a p - ry A a z) ⬝ᵥ (p.y-u.y) ≤ e) :
    cost g p u ≤ divergence A a z u - divergence A a p u - divergence A a z p + e := by
  have hx := best u.x hu.1
  have d := three A a z p u
  unfold cost
  simp only [sub_dotProduct,add_dotProduct,dotProduct_sub] at hx hy d ⊢
  linarith

private theorem forward_spec (norm : Columns A) (ha : 16 ≤ a)
    (hz : Valid z) (ht : Interior t) (acc : Accurate E δ g) :
    let p := forward A g z E a t
    Valid p ∧ Best A (g.x - rx A z) p ∧ ∀ w, Simplex w →
      (g.y + ry A a p - ry A a z) ⬝ᵥ (p.y-w) ≤ a*kl t w + 2*a*δ := by
  intro p
  let s := respond A g z t
  obtain ⟨hs,bs⟩ : Valid s ∧ Best A (g.x - rx A z) s := respond_spec A g z ht
  obtain ⟨hw,bd⟩ := update_spec norm ha hz hs ht acc
  obtain ⟨hp,bp⟩ : Valid p ∧ Best A (g.x - rx A z) p := respond_spec A g z hw
  refine ⟨hp,bp,fun w h => ?_⟩
  have res : (g.y + ry A a s - ry A a z) ⬝ᵥ (p.y-w) ≤
      a*(kl t w - kl p.y w - kl t p.y) + 2*a*δ := bd w h
  have sm := norm.smooth ha hs hp h bs bp
  change (ry A a p - ry A a s) ⬝ᵥ (p.y-w) ≤ a * kl t p.y + a * kl p.y w at sm
  simp only [sub_dotProduct,add_dotProduct] at sm res ⊢
  linarith

theorem predict (norm : Columns A) (ha : 16 ≤ a) (hz : Valid z) (acc : Accurate E δ g) :
    let p := forward A g z E a z.y
    Valid p ∧ ∀ u, Feasible u → cost g p u ≤
      divergence A (2*a) z u - divergence A a p u - divergence A a z p + 2*a*δ := by
  intro p
  obtain ⟨hp,bp,bd⟩ := forward_spec norm ha hz hz.2 acc
  refine ⟨hp,fun u hu => ?_⟩
  have c := combine bp hu (bd u.y hu.2)
  have d : divergence A (2*a) z u = divergence A a z u + a * kl z.y u.y := by
    unfold divergence
    ring
  rw [d]
  exact c.trans (by unfold p; linarith)

theorem correct (norm : Columns A) (ha : 16 ≤ a) (hz : Valid z)
    (ht : Interior t) (acc : Accurate E δ g) :
    let p := forward A g z E a t
    let w := auxiliary A g z E a t
    Valid p ∧ Interior w ∧ ∀ u, Feasible u → cost g p u ≤
      divergence A a z u - divergence A a p u - divergence A a z p +
      a * (kl t u.y - kl w u.y) + 4*a*δ := by
  intro p w
  obtain ⟨hp,bp,bd⟩ := forward_spec norm ha hz ht acc
  obtain ⟨hw,hd⟩ := update_spec norm ha hz hp ht acc
  refine ⟨hp,hw,fun u hu => ?_⟩
  rw [add_assoc]
  apply combine bp hu
  have r := bd w hw.simplex
  have d := hd u.y hu.2
  change (g.y + ry A a p - ry A a z) ⬝ᵥ (w-u.y) ≤
    a*(kl t u.y - kl w u.y - kl t w) + 2*a*δ at d
  change (g.y + ry A a p - ry A a z) ⬝ᵥ (p.y-w) ≤ a*kl t w + 2*a*δ at r
  simp only [dotProduct_sub] at r d ⊢
  linarith

end RAMLib.BoxSimplex
