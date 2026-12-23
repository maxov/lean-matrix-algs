import Algorithms.Graph.MaxFlow.Theory.Bisection
import Algorithms.Solvers.BoxSimplex.Theory.Arithmetic

/-! Accelerated max-flow bisection on a compact graph with a congestion
approximator. Every saddle query uses a concrete arithmetic-only iteration.
The ratio hypothesis bounds the field exponentials needed on the entire
adaptive search. The iteration counts here are mathematical schedules.
Compiling and charging the accelerated steps is separate. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex
open Finset

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype I]
    {G : Network V E} {C : I → Finset V} {s t : V} {K ε q : ℝ} {L T Y : ℕ}

omit [Fintype I] in
theorem tests_nonempty (ne : s ≠ t) (ctrl : G.Controls C K) : Nonempty I := by
  by_contra h
  let r := K * G.cut {s} + 1
  obtain ⟨f,eq,bd⟩ := ctrl (pair s t r) (by simp [pair_sum])
    (fun i => False.elim (h ⟨i⟩))
  have b := (le_abs_self _).trans (bd.cut_le {s})
  rw [eq,pair_sum,ite_eq_left (mem_singleton_self _),ite_eq_right (by simpa using ne.symm),
    sub_zero] at b
  unfold r at b
  linarith

omit [Fintype V] [Fintype I] in
theorem offset_le (ratio : G.Ratio L) (lo : 0 ≤ q) (hi : q ≤ ∑ e, G.cap e)
    (C : I → Finset V) (s t : V) (j : I × Bool) :
    |offset G C s t q j| ≤ 2^L := by
  have sign : |signOf j.2| = 1 := by simp [signOf]; split <;> simp
  have bd : |∑ v ∈ C j.1, pair s t q v| ≤ q := by
    rw [pair_sum,abs_le]
    split_ifs <;> constructor <;> linarith
  rw [offset,abs_div,abs_mul,sign,one_mul,scale]
  rcases (G.cut_nonneg (C j.1)).eq_or_lt with h|h
  · rw [ite_eq_left h.symm,abs_of_nonneg lo]
    rcases lo.eq_or_lt with zero|pos
    · rw [← zero,div_zero]; positivity
    exact (div_le_one_of_le₀ bd pos.le).trans (one_le_pow₀ (by norm_num))
  rw [ite_eq_right h.ne',abs_of_pos (show 0 < 2*G.cut (C j.1) by positivity),div_le_iff₀ (by positivity)]
  linarith [volume_le ratio _ h]

/-- Iterations per threshold query. Here `d` counts the signed tests,
`T` bounds four times the distortion, and `Y` bounds inverse accuracy. -/
def iterations (T Y d : ℕ) := 1024 * T * Y * (d.log2+1)

def acceleratedQuery (G : Network V E) (C : I → Finset V) (s t : V)
    (T L Y : ℕ) (q : ℝ) : (E → ℝ) × (I × Bool → ℝ) :=
  let n := iterations T Y (Fintype.card (I × Bool))
  let exp := RAMLib.BoxSimplex.factor (RAMLib.BoxSimplex.squarings L n)
  let p := RAMLib.BoxSimplex.solve (coefficient G C q) (offset G C s t q) 0 exp n
  (p.x,p.y)

omit [Fintype V] in
private theorem game (G : Network V E) (C : I → Finset V) (s t : V) (q : ℝ)
    (x : E → ℝ) (y : I × Bool → ℝ) :
    payoff G C s t q x y =
      RAMLib.BoxSimplex.payoff (coefficient G C q) (offset G C s t q) 0 x y := by
  simp only [payoff,score_eq,RAMLib.BoxSimplex.payoff, Pi.zero_apply,zero_mul,sum_const_zero,zero_add,
    dotProduct,RAMLib.BoxSimplex.score]

private theorem enough {d : ℕ} (hk : 1 ≤ K) (wide : 4*K ≤ T) (pos : 0 < ε) (inv : 1/ε ≤ Y) :
    0 < iterations T Y d ∧
    225 * (d.log2 + 1 : ℝ) / iterations T Y d ≤ ε/(12*K) := by
  have tp : 0 < T := by exact_mod_cast (show 0 < (T:ℝ) by linarith)
  have yp : 0 < Y := by exact_mod_cast (show 0 < (Y:ℝ) from lt_of_lt_of_le (by positivity) inv)
  have kp : 0 < K := by linarith
  have ip : 0 < iterations T Y d := by unfold iterations; positivity
  refine ⟨ip,?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  unfold iterations
  push_cast
  have h := (div_le_iff₀ pos).mp inv
  have k := mul_le_mul wide h (by norm_num) (Nat.cast_nonneg _)
  have l := mul_le_mul_of_nonneg_right k (show (0:ℝ) ≤ d.log2+1 by positivity)
  linarith [mul_pos kp (show (0:ℝ) < d.log2+1 by positivity)]

omit [Fintype V] in
theorem acceleratedQuery_spec [Nonempty I] (hk : 1 ≤ K) (ratio : G.Ratio L)
    (wide : 4*K ≤ T) (pos : 0 < ε) (inv : 1/ε ≤ Y) (C : I → Finset V)
    (s t : V) (lo : 0 ≤ q) (hi : q ≤ ∑ e, G.cap e) :
    let (x,y) := acceleratedQuery G C s t T L Y q
    Saddle G C s t q x y (ε/(12*K)) := by
  obtain ⟨ip,accuracy⟩ := enough (d := Fintype.card (I × Bool)) hk wide pos inv
  have norm : RAMLib.BoxSimplex.Columns (coefficient G C q) :=
    fun j => (column_norm G C q j).trans (by norm_num)
  obtain ⟨valid,gap⟩ := RAMLib.BoxSimplex.arithmetic_spec 0 norm ip (offset_le ratio lo hi C s t)
  refine ⟨valid.1,valid.2,fun x y hx hy => ?_⟩
  rw [game,game]
  exact (gap ⟨x,y⟩ ⟨hx,hy⟩).trans (add_le_add le_rfl accuracy)

variable [DecidableEq E]

def accelerated (G : Network V E) (C : I → Finset V) (s t : V) (ε : ℝ) (T L Y : ℕ) :=
  search G C s t ε T L (acceleratedQuery G C s t T L Y) (calls L Y)

/-- The saddle oracle is discharged, including the zero-flow case. -/
theorem accelerated_spec (ne : s ≠ t) (ctrl : G.Controls C K) (hk : 1 ≤ K) (ratio : G.Ratio L)
    (wide : 4*K ≤ T) (pos : 0 < ε) (hi : ε ≤ 1) (inv : 1/ε ≤ Y) :
    let z := accelerated G C s t ε T L Y
    let value := z.threshold/(1+ε/2)
    Separates s t z.side ∧ G.ApproxMax s t ε value z.current ∧ G.cut z.side ≤ (1+ε)*value := by
  let _ := tests_nonempty ne ctrl
  exact search_approx (query := acceleratedQuery G C s t T L Y) ne ctrl hk ratio wide pos hi inv
    (fun _ lo bound => acceleratedQuery_spec hk ratio wide pos inv C s t lo bound)

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex
