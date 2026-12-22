import Algorithms.Laplacian.Elimination.Theory.SampledFactor
import Algorithms.Laplacian.Elimination.PivotDraw
import Algorithms.Laplacian.Sampling.Quantile.Law

/-! Expected work and a cap bound for the two sampling kernels. One
uniform tape entry selects the vertex. Two independent blocks of length
equal to its degree supply all pairs. Each call uses a fresh block. -/
namespace GraphAlgorithms.Elim
open MatrixAlgorithms (D Vec)
noncomputable section
open Finset MeasureTheory Quantile
variable {n m : ℕ} {V : Finset (Fin n)}

def poolFee (k : ℕ) := 37 + 37 * Nat.clog 2 k
def poolBudget (k : ℕ) := ∑ j ∈ range k, poolFee (j+1)

theorem pool_bound (k : ℕ) : poolBudget k ≤ k * poolFee k := by
  unfold poolBudget
  apply (sum_le_card_nsmul _ _ (poolFee k) ?_).trans
  · simp
  intro j hj
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.clog_monotone _ (mem_range.mp hj))) _

def charge (k : ℕ) (z : Store n) := poolBudget k + z.batchBudget

theorem charge_step (s : Store n) (k : Fin n) (hk : k ∈ V) (t : Tape (degree s.edges k))
    (z : Store n) :
    charge V.card z + (s.step k t).batchBudget =
      poolFee V.card + batchCost (degree s.edges k) +
      (charge (V.erase k).card z + s.batchBudget) := by
  have pos := card_pos.mpr (show V.Nonempty from ⟨k,hk⟩)
  have eq : poolBudget V.card = poolBudget (V.card-1) + poolFee V.card := by
    unfold poolBudget
    conv_lhs => rw [← Nat.sub_add_cancel pos,sum_range_succ]
    rw [Nat.sub_add_cancel pos]
  simp only [charge,Store.step,card_erase_of_mem hk,eq]
  omega

/-- The recurrence uses the laws of the actual command outputs.
A separate encoder may be used for every newly selected star. -/
theorem from_tapes (s : Store n) (f : Store n → ℝ) (v : Fin (m+1) → Fin n)
    {w p : ℕ} (pool : ℝ → D) (hp : ∀ u, u ∈ Set.Ico (0:ℝ) 1 →
      Pool.Machine.Stored V v p (pool u) ∧ (pool u).regs 13 = .inr u)
    (fit : 2*(m+1) < 2^w) (room : p+m < 2^w) (wide : n ≤ 2^w)
    (q : Fin n → ℕ) (init : Fin n → Input → D)
    (ok : ∀ k, Machine.Loaded (weights s.edges k) (weights_pos s.edges k) (q k) (init k))
    (space : ∀ k, q k + 3*degree s.edges k+2 < 2^w) :
    run V s f =
      ∑ k ∈ V, (volume (Pool.Machine.event w pool k)).toReal *
        ∑ t, ((volume.prod volume)
          (Machine.event w (q k) (weights s.edges k) (weights_pos s.edges k) (init k) t)).toReal *
          run (V.erase k) (s.step k t) f := by
  have ne : V.Nonempty := ⟨v 0,((hp 0 ⟨le_rfl,zero_lt_one⟩).1.mem _).mpr ⟨0,rfl⟩⟩
  rw [unfold_run ne,sum_div]
  refine sum_congr rfl fun k hk => ?_
  rw [Pool.Machine.law pool hp fit room wide k hk,one_div,inv_mul_eq_div]
  simp_rw [Machine.law (ok k) (space k)]

theorem ram_update_mean {w p : ℕ} (L : Bag n) (k : Fin n) (x : Vec n)
    (init : Input → D) (ok : Machine.Loaded (weights L k) (weights_pos L k) p init)
    (fit : p+3*degree L k+2 < 2^w) :
    (∑ t, ((volume.prod volume)
        (Machine.event w p (weights L k) (weights_pos L k) init t)).toReal *
        (graph (update L k t)).energy x) = MatrixAlgorithms.SparseFactor.quad
          (Schur.schur (graph L).lap k) x := by
  simp_rw [Machine.law ok fit]
  exact update_mean _ _ _

def bound (k M : ℕ) : ℝ :=
  (k : ℝ) * poolFee k + (21 * k + (rate M : ℝ) * (2 * M * (1 + Nat.clog 2 k)))

theorem expected_charge (G : Graph n m) (r : ℕ) (hr : 0 < r) (V : Finset (Fin n)) :
    run V (initial (split G r hr)) (fun z => (charge V.card z : ℝ)) ≤
      bound V.card (m*r) := by
  let s := initial (split G r hr)
  have eq : (fun z : Store n => (charge V.card z : ℝ)) =
      fun z => (poolBudget V.card : ℝ) + 1 * (z.batchBudget : ℝ) := by
    funext z
    simp [charge]
  rw [eq,affine,one_mul,bound]
  apply add_le_add
  · exact_mod_cast pool_bound V.card
  apply (expected_batches G r hr V).trans
  exact le_of_eq (by push_cast; ring)

theorem cap (G : Graph n m) (r : ℕ) (hr : 0 < r) (V : Finset (Fin n))
    (limit : ℝ) (hl : 0 < limit) :
    run V (initial (split G r hr))
      (fun z => if limit ≤ (charge V.card z : ℝ) then (1:ℝ) else 0) ≤
        bound V.card (m*r) / limit := by
  rw [le_div_iff₀ hl,mul_comm]
  have eq := affine V (initial (split G r hr)) 0 limit
    (fun z => if limit ≤ (charge V.card z : ℝ) then (1:ℝ) else 0)
  rw [zero_add] at eq
  rw [← eq]
  refine (run_mono ?_).trans (expected_charge G r hr V)
  intro y _
  split
  · simpa using ‹limit ≤ (charge V.card y : ℝ)›
  simp

end
end GraphAlgorithms.Elim
