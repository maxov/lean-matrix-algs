import Algorithms.Laplacian.Sparsification.Theory.Grid
import Algorithms.Laplacian.Sampling.Quantile.Theory.Ticket

/-! A predicate on the three independent finite tapes. It includes the
factor work budget, the nonempty score test and the spectral guarantee
for the actual sample obtained by binary search. -/
noncomputable section
namespace GraphAlgorithms.Graph.Sparsification
open MatrixAlgorithms RAMLib.Random GraphAlgorithms.Elim Resistance
variable {n m r k K Y : ℕ} {G : Graph n m} {ε : ℝ}

abbrev Tickets (m k K : ℕ) := Fin k → Fin (2 ^ drawBits m k K)

def selected (G : Graph n m) (y : Fin r → Vec n) (hm : 0 < m)
    (x : Tickets m k K) : Graph n k :=
  sample G _ (mass_nn G.inUnits y) (Quantile.ticket hm (score G.inUnits y) ∘ x)

def ValidDraws (G : Graph n m) (y : Fin r → Vec n) (x : Tickets m k K) (ε : ℝ) :=
  0 < ∑ e, score G.inUnits y e ∧ ∃ hm : 0 < m, G.Sparsifies (selected G y hm x) k ε

theorem draw_risk (G : Graph n m) (y : Fin r → Vec n) (k K : ℕ) (ε : ℝ) :
    mean (fun x : Tickets m k K => miss (ValidDraws G y x ε)) = finiteDraws G y k K ε := by
  unfold finiteDraws
  split
  · next h =>
    symm
    apply mean_equiv (Equiv.arrowCongr (Equiv.refl _) (binary _))
    intro x
    have hm : 0 < m := by
      by_contra! z
      obtain rfl := Nat.eq_zero_of_le_zero z
      simp at h
    exact congrArg miss (propext ⟨fun ok => ⟨h,hm,ok⟩,fun ⟨_,_,ok⟩ => ok⟩)
  next h =>
    simp only [ValidDraws,h,false_and,miss,ite_false,mean_const]

abbrev Signs (m K : ℕ) := Fin (probes m K) → Fin m → Bool

def ValidSample (G : Graph n m) (K Y : ℕ) (ε : ℝ)
    (t : Accelerated.Tape n m K) (σ : Signs m K) (x : Tickets m (draws n m K Y) K) :=
  let z := Accelerated.sampled G.inUnits K t
  Accelerated.fast n m K z ∧ ValidDraws G (table G z.1 2 (1/2) σ) x ε

theorem sample_risk (h : G.PositiveConnected) (hn : 1 < n) (hk : 0 < K)
    (he : 0 < ε) (small : ε ≤ 1/2) (inv : 1/ε ≤ Y) :
    mean (fun t => mean fun σ => mean fun x => miss (ValidSample G K Y ε t σ x)) ≤ 7 / K := by
  refine le_trans ?_ (sparsify_bits h hn hk he small inv)
  unfold Accelerated.bounded
  apply mean_mono
  intro t
  dsimp only [ValidSample]
  split
  · next fast =>
    simp only [fast,true_and,draw_risk,gridTrial,le_refl]
  next slow =>
    simp only [slow,false_and,miss,ite_false,mean_const,le_refl]

end GraphAlgorithms.Graph.Sparsification
