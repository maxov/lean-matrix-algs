import Algorithms.Laplacian.Execution.Setup.Work

/-! Explicit coefficients for real confidence exponents, with the bit
source overhead separated from the graph work. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact.Setup
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section

variable {n m w : ℕ} {G : Graph n m} {b : Vec n} {δ η ε : ℝ} {s : D}

def leading (n m : ℕ) (δ η : ℝ) :=
  (δ/η)^2 * m * (1+(Nat.clog 2 n:ℝ))^3

theorem levels_le (n : ℕ) (hd : 1 < δ) :
    (levels n (confidence n δ):ℝ) ≤ 4*δ*(1+(Nat.clog 2 n:ℝ)) := by
  have a := Nat.ceil_lt_add_one (by linarith : 0 ≤ δ)
  rw [levels_eq,exponent]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 n)]

theorem leading_bound (hm : n ≤ 2*m) (hd : 1 < δ) (he : 0 < η) (half : η ≤ 1/2) :
    (↑((m+n)*copies n δ η*(1+Nat.clog 2 n)):ℝ) ≤ 50000*leading n m δ η := by
  have d := levels_le n hd
  have c : (⌈η⁻¹⌉₊:ℝ) ≤ 2*η⁻¹ := by
    have : 1 ≤ η⁻¹ := (one_le_inv₀ he).mpr (by linarith)
    linarith [Nat.ceil_lt_add_one (inv_pos.mpr he).le]
  have e : (m:ℝ)+n ≤ 3*(m:ℝ) := by exact_mod_cast (show m+n ≤ 3*m by omega)
  unfold leading copies copiesFor
  push_cast
  refine le_trans (b := 3*(m:ℝ) * (256 * (2*η⁻¹)^2 *
    (4*δ*(1+(Nat.clog 2 n:ℝ)))^2) * (1+(Nat.clog 2 n:ℝ))) ?_ ?_
  · gcongr
  rw [div_eq_mul_inv]
  refine le_trans (b := 49152*((δ*η⁻¹)^2 * m * (1+(Nat.clog 2 n:ℝ))^3)) (le_of_eq (by ring)) ?_
  gcongr; norm_num

structure Rates (n m : ℕ) (δ η : ℝ) (src : Online.Source) (p : ℕ) (plan : Plan) : Prop where
  mean : (↑(plan.meanTime n m (copies n δ η)+src.cost+Fallback.time n):ℝ) ≤
    250000000*loadFactor src p*leading n m δ η
  peak : (↑(plan.deadline n m (copies n δ η) (confidence n δ)+src.cost+Fallback.time n):ℝ) ≤
    2400000000*loadFactor src p*δ*leading n m δ η
  random : (↑(2*Plan.samples n m (copies n δ η)*src.calls):ℝ) ≤
    500000*src.calls*leading n m δ η
  sparse : (↑(n + meanBound n m (copies n δ η)):ℝ) ≤ 150000*leading n m δ η

theorem rates {src : Online.Source} {p : ℕ} {plan : Plan}
    (hm : n ≤ 2*m) (hd : 1 < δ) (he : 0 < η) (half : η ≤ 1/2)
    (cost : Charges src n ((m+n)*copies n δ η) p plan) : Rates n m δ η src p plan := by
  let M := (m+n)*copies n δ η
  let H := 1+Nat.clog 2 n
  let l := levels n (confidence n δ)
  let u := loadFactor src p
  have b : (↑(M*H):ℝ) ≤ 50000*leading n m δ η := leading_bound hm hd he half
  have d : (l:ℝ) ≤ 4*δ*H := by simpa [H,l] using levels_le n hd
  have hp : 0 < δ := by linarith
  have v : n ≤ M*H := (Nat.le_add_left _ _).trans
    ((Nat.le_mul_of_pos_right _ (pos n δ he)).trans (Nat.le_mul_of_pos_right _ (by unfold H; omega)))
  obtain ⟨a,c⟩ := cost.envelope (pos n δ he) (confidence n δ)
  have e : meanBound n m (copies n δ η) = 2*(M*H) := by unfold meanBound M H; ring
  constructor
  · refine (Nat.cast_le.mpr a).trans ?_
    rw [mul_assoc (5000 * _),Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left b (by positivity)).trans (le_of_eq (by ring))
  · refine (Nat.cast_le.mpr c).trans ?_
    change (↑(12000*u*M*l):ℝ) ≤ 2400000000*u*δ*_
    push_cast
    refine (mul_le_mul_of_nonneg_left d (by positivity)).trans ?_
    rw [Nat.cast_mul] at b
    exact le_trans (le_of_eq (by ring) :
      (12000:ℝ)*u*M*(4*δ*H) ≤ 48000*u*δ*(M*H)) ((mul_le_mul_of_nonneg_left b
        (by positivity)).trans (le_of_eq (by ring)))
  · have le : 2*Plan.samples n m (copies n δ η)*src.calls ≤ 10*src.calls*(M*H) := by
      rw [Plan.samples,e,show 10*src.calls*(M*H) = (10*(M*H))*src.calls by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    refine (Nat.cast_le.mpr le).trans ?_
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left b (by positivity)).trans (le_of_eq (by ring))
  have le : n+meanBound n m (copies n δ η) ≤ 3*(M*H) := by omega
  refine (Nat.cast_le.mpr le).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left b (by positivity)).trans (le_of_eq (by ring))

theorem word_cost (n m p : ℕ) (δ η ε : ℝ) :
    loadFactor (device .word n m δ η ε) p = 10+p ∧
    (device .word n m δ η ε).calls = 1 := ⟨rfl,rfl⟩

theorem bit_cost (n m p : ℕ) (δ η ε : ℝ) :
    loadFactor (device .bit n m δ η ε) p = 13+6*bits n m δ η+p ∧
    (device .bit n m δ η ε).calls = bits n m δ η := by
  refine ⟨?_,rfl⟩
  change 1+((6*bits n m δ η+4+5)*1+3)+p = _
  omega

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact.Setup
