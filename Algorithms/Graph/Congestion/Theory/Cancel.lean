import Algorithms.Graph.Congestion.Theory.Forest

/-! A root edge pointing into the same tree closes a cycle. Subtract
the bottleneck around it, including the new edge, without linking it. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset Classical
variable {V E : Type} [DecidableEq V] [Fintype E] {G : Network V E}
  {f g : E → ℝ} {A : Finset V} {e : E}

def loopFlow (f g : E → ℝ) (e : E) (q : ℝ) (i : E) :=
  q*g i + if i = e then (if 0 < f e then q else -q) else 0

theorem Along.loop_net (path : G.Along f (G.headAt f e) (G.tailAt f e) A g) (q : ℝ) :
    G.net (loopFlow f g e q) = 0 := by
  let k := if 0 < f e then q else -q
  change G.net ((fun i => q*g i) + (fun i => if i = e then k else 0)) = 0
  rw [net_add,net_smul,path.divergence]
  ext v
  have at_e : G.net (fun i => if i = e then k else 0) v = G.column e v * k := by
    simp [net,mul_ite]
  rw [Pi.add_apply,at_e]
  simp only [Pi.zero_apply,pair,headAt,tailAt,k,column]
  split_ifs <;> ring

theorem Along.cancel (path : G.Along f (G.headAt f e) (G.tailAt f e) A g)
    (nz : f e ≠ 0) (off : g e = 0) :
    let q := pathAmount f g (min |f e| |f e|)
    0 < q ∧ (∀ i, |f i - loopFlow f g e q i| + |loopFlow f g e q i| = |f i|) ∧
      (live (f-loopFlow f g e q)).card < (live f).card := by
  have pos := abs_pos.mpr nz
  have spec := path.bottleneck
    (b := fun _ => |f e|) (r := fun _ => |f e|) pos pos
  generalize pathAmount f g (min |f e| |f e|) = q at spec ⊢
  obtain ⟨qp,ub,_,pay,sat⟩ := spec
  have edge : |f e - loopFlow f g e q e| + |loopFlow f g e q e| = |f e| ∧
      (q = |f e| → f e - loopFlow f g e q e = 0) := by
    rcases lt_or_gt_of_ne nz with neg|p
    · rw [abs_of_neg neg] at ub
      simp [loopFlow,off,neg.not_gt,abs_of_neg neg,abs_of_pos qp,
        abs_of_nonpos (show f e + q ≤ 0 by linarith)]
      grind
    rw [abs_of_pos p] at ub
    simp [loopFlow,off,p,abs_of_pos p,abs_of_pos qp,abs_of_nonneg (sub_nonneg.mpr ub)]
    grind
  have paid (i) : |f i - loopFlow f g e q i| + |loopFlow f g e q i| = |f i| := by
    by_cases eq : i = e
    · exact eq.symm ▸ edge.1
    simpa [loopFlow,eq] using pay i
  refine ⟨qp,paid,card_lt_card ⟨live_residual paid,?_⟩⟩
  intro sub
  have stay (i) (m : f i ≠ 0) : f i - loopFlow f g e q i ≠ 0 :=
    (mem_live (f-loopFlow f g e q) i).mp (sub ((mem_live f i).mpr m))
  rcases sat with eq|eq|⟨i,ne,z⟩
  · exact stay e nz (edge.2 eq)
  · exact stay e nz (edge.2 eq)
  have diff : i ≠ e := by rintro rfl; simp [off] at z; contradiction
  exact stay i ne (by simpa [loopFlow,diff] using z)

end GraphAlgorithms.Congestion.Network
