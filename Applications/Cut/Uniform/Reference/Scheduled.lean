import Applications.Cut.Uniform.Reference.Generated
import Algorithms.Graph.FairFlow.Execution
import Algorithms.Graph.FairFlow.Theory.Growth

/-! Use the computed fair solver and its instruction count on the
rounded network. The only free hierarchy price is local preparation. -/
noncomputable section
namespace UniformCut.RAM
open GraphAlgorithms Sides Observed MeasureTheory Routing.Partitions
open GraphAlgorithms.Congestion (levels)
open GraphAlgorithms.Congestion.Network (qualityBound confidence scheduledRate fairWidth computedRoutine)

variable {n m : ℕ} (G : GraphAlgorithms.Graph n m)

private theorem join_prices {x y w d e : ℕ} (wide : 2 ≤ w) (le : e ≤ d)
    (a : x ≤ w^e) (b : y ≤ w^d) : x+y ≤ w^(d+1) :=
  (Nat.add_le_add (a.trans (Nat.pow_le_pow_right (by omega) le)) b).trans
    ((Nat.mul_two (w^d)).symm.le.trans
      ((Nat.mul_le_mul_left _ wide).trans (Nat.pow_succ w d).symm.le))

set_option exponentiation.threshold 1024 in
theorem scheduled_price {p h : ℕ} (hn : 2 ≤ n) (large : 711 ≤ p)
    (price : h ≤ Work.bits n ^ (p+31)) :
    scheduledRate (Work.hierarchyDepth n) + h ≤ Work.bits n ^ (p+32) :=
  join_prices (d := p+31) (e := 742) (Work.bits_two hn) (by omega)
    (Congestion.Network.scheduled_scaled (Work.bits_two hn)) price

def ScheduledSetup {b : ℕ} (H : Congestion.Network (Fin n) (Fin m))
    (p : ℕ) (u : Congestion.Network.Tape (Fin n) b (confidence b b)) :=
  letI : Congestion.Network.FairRoutine (Fin n) (Fin m) := computedRoutine b
  H.measuredCalls b u ∧
    ∀ localPrice other, localPrice ≤ Work.bits n^(p+31) → other ≤ (n+m)*Work.bits n^(p+95) →
      ∃ cost, H.ConstructionRun b (confidence b b) (fairWidth b) (H.scheduledFee b) localPrice u cost ∧
        other + cost ≤ (n+m)*Work.bits n^(p+96)

theorem scheduled
    (hn : 2 ≤ n) (loopfree : ∀ e, G.src e ≠ G.dst e)
    (pos : ∀ e, 0 < G.weight e) (connected : ∀ S, Cut.Valid S → 0 < Cut.capacity G S)
    (density : m ≤ n^2) (c : ℕ) (p : ℕ) (large : 711 ≤ p) :
    let vs := List.finRange n
    let es := List.finRange m
    let b := Work.hierarchyDepth (List.finRange n).length
    letI : Congestion.Network.FairRoutine (Fin n) (Fin m) := computedRoutine b
    let a := confidence b b
    let K := 2 * qualityBound b a
    let r := Work.precision (List.finRange n).length (p+96) c
    ∃ t F, ∃ cert : Clipping.Certificate vs es G.src G.dst G.weight t F,
    ∃ out : Congestion.Network.Tape (Fin n) b a → ControllerOutput n,
      (∀ u, UsesFamily G loopfree t K r p F
        (levels id ((Work.roundedNetwork G.src G.dst cert).generate b a u).1) (out u)) ∧
      (∃ valid : Congestion.Network.Tape (Fin n) b a → Prop, SC.risk valid ≤ 1/2^b ∧
        Congestion.Network.BitRun b (Fintype.equivFin (Fin n)) valid ∧
        ∀ u, valid u → ScheduledSetup (Work.roundedNetwork G.src G.dst cert) p u ∧
          controllerRisk G F (out u) ≤ ((n:ℝ)^c)⁻¹) ∧
      SC.av (fun u => controllerRisk G F (out u)) ≤ 1/2^b + ((n:ℝ)^c)⁻¹ := by
  let b := Work.hierarchyDepth (List.finRange n).length
  let _ : Congestion.Network.FairRoutine (Fin n) (Fin m) := computedRoutine b
  obtain ⟨t,F,cert,out,uses,⟨valid,risk,ok⟩,avg⟩ :=
    generated_supplied G hn loopfree pos connected density c p
  have input := Work.rounded_input (graph G loopfree) (by simpa using hn) cert
  refine ⟨t,F,cert,out,uses,⟨valid,risk,input.bits _ risk,?_⟩,avg⟩
  intro u hu
  obtain ⟨during,cover,fail⟩ := ok u hu
  refine ⟨⟨input.measured during,?_⟩,fail⟩
  intro h other hp extra
  exact cover _ _ h other _ input.scheduledPrice (by simpa using input.projection_fit)
    (by rw [List.length_finRange]; exact scheduled_price hn large hp) extra

end UniformCut.RAM
