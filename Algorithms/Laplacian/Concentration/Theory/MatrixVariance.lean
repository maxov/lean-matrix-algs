import Algorithms.Laplacian.Concentration.Theory.TraceBudget
import Algorithms.Laplacian.Elimination.Theory.Process

/-! A single pivot's contribution to squared Frobenius error. The
variance charge uses the current star, averaged over eligible pivots. -/
namespace GraphAlgorithms.Elim
open MatrixAlgorithms (Vec)
noncomputable section
open Finset GraphAlgorithms.Schur Moment
variable {n m d r c : ℕ} {G : Graph n m} {U : Fin d → Vec n}
  {a : Store n} {k : Fin n} {L : Bag n}

/-- The probes X are fixed before sampling. In particular they can
consist of one vector, or all the energy coordinates. -/
def actionSquare (X : Fin c → Vec n) (U : Fin d → Vec n) (E : Mat n) :=
  ∑ i, ∑ j, (form E (X i) (U j))^2

variable (X : Fin c → Vec n)

def squares (X : Fin c → Vec n) (U : Fin d → Vec n) (L : Bag n) (k : Fin n) (t : Tape (degree L k)) :=
  ∑ i, ∑ j, ∑ p, (edgeForm (X i) (U j) (draw L k (t p)))^2

theorem squares_le (norm : Normalized G U) (light : Bounded G r L) (k : Fin n)
    (t : Tape (degree L k)) :
    (r:ℝ) * squares X U L k t ≤ mass X (batch L k t) := by
  have eq : mass X (batch L k t) = ∑ p, edgeTrace X (draw L k (t p)) := by
    simp only [mass,energy,batch,List.map_ofFn,List.sum_ofFn,Function.comp_apply,edgeTrace]
    rw [sum_comm]
  rw [eq,squares]
  have swap (i) : (∑ j, ∑ p, (edgeForm (X i) (U j) (draw L k (t p)))^2) =
      ∑ p, ∑ j, (edgeForm (X i) (U j) (draw L k (t p)))^2 := sum_comm
  simp_rw [swap]
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun p _ => edge_square (light.draw k (t p)) norm X

theorem pivot_variance (norm : Normalized G U) (light : Bounded G r a.edges)
    (zero : a.diag k = 0) (E : Mat n) :
    avg (weights a.edges k) (fun t => (r:ℝ) * actionSquare X U (E + a.delta k t)) ≤
      (r:ℝ) * actionSquare X U E + mass X (star a.edges k) := by
  let w := weights a.edges k
  have total : avg w (fun t => actionSquare X U (E + a.delta k t)) ≤
      actionSquare X U E + avg w (squares X U a.edges k) := by
    unfold actionSquare
    rw [Moment.sums]
    have eq : avg w (squares X U a.edges k) =
        ∑ i, ∑ j, avg w (fun t => ∑ p, (edgeForm (X i) (U j) (draw a.edges k (t p)))^2) := by
      unfold squares
      simp only [Moment.sums]
    rw [eq,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [Moment.sums,← sum_add_distrib]
    exact sum_le_sum fun j _ => form_variance zero E _ _
  rw [Moment.scale]
  refine (mul_le_mul_of_nonneg_left total (Nat.cast_nonneg _)).trans ?_
  rw [mul_add,← Moment.scale]
  exact add_le_add le_rfl ((Moment.mono (weights_pos a.edges k)
    (squares_le X norm light k)).trans (mass_batch X a.edges k))

def reserve (X : Fin c → Vec n) (U : Fin d → Vec n) (r q : ℕ) (a : Store n) (E : Mat n) :=
  (r:ℝ) * actionSquare X U E + 2 * harmonic q * mass X a.edges

theorem pivot_reserve (norm : Normalized G U) (light : Bounded G r a.edges)
    (zero : a.diag k = 0) (E : Mat n) (q : ℕ) :
    avg (weights a.edges k)
      (fun t => reserve X U r q (a.step k t) (E + a.delta k t)) ≤
    reserve X U r q a E + mass X (star a.edges k) := by
  have nn : 0 ≤ harmonic q := harmonic_mono (Nat.zero_le _)
  unfold reserve
  rw [Moment.add,Moment.scale _ (2 * harmonic q),add_right_comm _ _ (mass X (star a.edges k))]
  exact add_le_add (pivot_variance X norm light zero E)
    (mul_le_mul_of_nonneg_left (mass_update X a.edges k) (by positivity))

theorem next_reserve (norm : Normalized G U) (light : Bounded G r a.edges)
    {V : Finset (Fin n)} (ne : V.Nonempty) (zero : ∀ k ∈ V, a.diag k = 0) (E : Mat n) :
    (∑ k ∈ V, avg (weights a.edges k) (fun t =>
      reserve X U r (V.erase k).card (a.step k t) (E + a.delta k t))) / V.card ≤
    reserve X U r V.card a E := by
  have pos : 0 < (V.card : ℝ) := by exact_mod_cast card_pos.mpr ne
  have recH : harmonic V.card = harmonic (V.card - 1) + 1 / V.card := by
    conv_lhs => rw [← Nat.sub_add_cancel (card_pos.mpr ne),harmonic]
    have eq : (V.card-1).succ = V.card := by have := card_pos.mpr ne; omega
    rw [← Nat.cast_succ,eq]
  rw [div_le_iff₀ pos]
  have step (k) (hk : k ∈ V) := pivot_reserve X norm light (zero k hk) E (V.card-1)
  refine le_trans (b := ∑ k ∈ V, (reserve X U r (V.card-1) a E + mass X (star a.edges k))) ?_ ?_
  · exact sum_le_sum fun k hk => by rw [card_erase_of_mem hk]; exact step k hk
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  refine (add_le_add le_rfl (mass_handshake X a.edges V)).trans (le_of_eq ?_)
  unfold reserve
  rw [recH]
  field_simp
  ring

end
end GraphAlgorithms.Elim
