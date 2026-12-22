import Algorithms.Laplacian.Concentration.Theory.PivotMoment

/-! Average trace of the remaining Laplacian and the sampled fill, in
the fixed energy coordinates of the original input. -/
namespace GraphAlgorithms.Elim
open MatrixAlgorithms (Vec)
noncomputable section
open Finset GraphAlgorithms.Schur MatrixAlgorithms.SparseFactor Moment
variable {n m d r : ℕ} {G : Graph n m} {U : Fin d → Vec n}

def edgeTrace (U : Fin d → Vec n) (e : Edge n) := ∑ i, cost (U i) e

def mass (U : Fin d → Vec n) (L : Bag n) := ∑ i, (graph L).energy (U i)

theorem mass_nonneg (U : Fin d → Vec n) (L : Bag n) : 0 ≤ mass U L :=
  sum_nonneg fun _ _ => Graph.energy_nonneg _ _

theorem Light.trace {e : Edge n} (h : Light G r e) (norm : Normalized G U) :
    (r:ℝ) * edgeTrace U e ≤ 1 := by
  let v : Vec d := fun i => U i e.a - U i e.b
  let z := ∑ i, v i ^ 2
  have eq : combine U v e.a - combine U v e.b = z := by
    rw [combine_at,combine_at,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [← mul_sub]; exact (sq _).symm
  have step := h (combine U v)
  rw [norm,cost,eq] at step
  have fact : edgeTrace U e = e.w * z := (mul_sum _ _ _).symm
  rw [fact]
  rcases (show 0 ≤ z from sum_nonneg fun i _ => sq_nonneg _).eq_or_lt with hz|hz
  · simp [← hz]
  apply le_of_mul_le_mul_right _ hz
  rw [one_mul]
  change (r:ℝ) * (e.w * z^2) ≤ z at step
  nlinarith only [step]

theorem edge_square {e : Edge n} (h : Light G r e) (norm : Normalized G U)
    {c : ℕ} (X : Fin c → Vec n) :
    (r:ℝ) * (∑ i, ∑ j, (edgeForm (X i) (U j) e)^2) ≤ edgeTrace X e := by
  have eq (i j) : (edgeForm (X i) (U j) e)^2 = cost (X i) e * cost (U j) e := by
    unfold edgeForm cost; ring
  simp only [eq,← mul_sum,← sum_mul,edgeTrace]
  rw [mul_comm (∑ i, cost (X i) e),← mul_assoc]
  exact mul_le_of_le_one_left (sum_nonneg fun _ _ => mul_nonneg e.pos.le (sq_nonneg _))
    (h.trace norm)

theorem mass_split (G : Graph n m) (norm : Normalized G U) (r : ℕ) (hr : 0 < r) :
    mass U (split G r hr) = d := by
  have eq (i) : (graph (split G r hr)).energy (U i) = 1 := by
    unfold Graph.energy
    rw [split_lap]
    exact norm.unit i
  simp [mass,eq]

theorem mass_handshake (U : Fin d → Vec n) (L : Bag n) (V : Finset (Fin n)) :
    ∑ k ∈ V, mass U (star L k) ≤ 2 * mass U L := by
  unfold mass
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i _
  simp only [energy]
  induction L with
  | nil => simp [star]
  | cons e l ih =>
    let c := cost (U i) e
    have nn : 0 ≤ c := mul_nonneg e.pos.le (sq_nonneg _)
    have le (k : Fin n) :
        ((star (e::l) k).map (cost (U i))).sum ≤ ((star l k).map (cost (U i))).sum +
          (if k = e.a then c else 0) + (if k = e.b then c else 0) := by
      have step : ((star (e::l) k).map (cost (U i))).sum =
          (if touches k e then c else 0) + ((star l k).map (cost (U i))).sum := by
        unfold star
        rw [List.filter_cons]
        split <;> simp [c]
      simp only [step,touches,decide_eq_true_eq]
      split_ifs <;> grind
    refine (sum_le_sum (fun k _ => le k)).trans ?_
    simp only [sum_add_distrib,sum_ite_eq',List.map_cons,List.sum_cons]
    change _ ≤ 2 * (c + _)
    split_ifs <;> linarith

theorem mass_update (U : Fin d → Vec n) (L : Bag n) (k : Fin n) :
    avg (weights L k) (fun t => mass U (update L k t)) ≤ mass U L := by
  unfold mass
  rw [Moment.sums]
  refine sum_le_sum fun i _ => ?_
  rw [avg,update_mean,schur_energy (lap_network _)]
  exact sub_le_self _ (div_nonneg (sq_nonneg _) ((lap_network _).diag _))

theorem mass_batch (U : Fin d → Vec n) (L : Bag n) (k : Fin n) :
    avg (weights L k) (fun t => mass U (batch L k t)) ≤ mass U (star L k) := by
  have eq (t) : mass U (update L k t) =
      mass U (rest L k) + mass U (batch L k t) := by
    simp [mass,energy,update,sum_add_distrib]
  have part : mass U L = mass U (rest L k) + mass U (star L k) := by
    rw [add_comm]
    simp only [mass,energy,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by
      simpa only [List.map_append,List.sum_append] using
        ((partition L k).map (cost (U i))).sum_eq.symm
  have h := mass_update U L k
  simp only [eq,Moment.add,Moment.const (weights_pos L k)] at h
  rw [part] at h
  exact le_of_add_le_add_left h

end
end GraphAlgorithms.Elim
