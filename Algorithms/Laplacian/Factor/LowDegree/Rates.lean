import Algorithms.Laplacian.Factor.LowDegree.Execution

/-! Combine the harmonic work bound, proposal tail and digit losses.
The resulting deadline and mean have the same confidence dependence. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section
open Setup
variable {n m r k : ℕ} {δ η : ℝ}

theorem size (hn : 1 < n) (m : ℕ) (δ : ℝ) (he : 0 < η) :
    levels n (confidence n δ)^2 ≤ (m+n)*Setup.copies n δ η ∧
    n*levels n (confidence n δ) ≤ (m+n)*Setup.copies n δ η := by
  have c : 0 < ⌈η⁻¹⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have h : levels n (confidence n δ)^2 ≤ Setup.copies n δ η :=
    Nat.le_mul_of_pos_left _ (by positivity)
  exact ⟨h.trans (Nat.le_mul_of_pos_left _ (by omega)),
    Nat.mul_le_mul (Nat.le_add_left _ _) ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans h)⟩

theorem sample_bound (small : n*levels n k ≤ (m+n)*r) :
    calls n m r k ≤ 9*((m+n)*r*(1+Nat.clog 2 n)) := by
  have := Nat.le_mul_of_pos_right ((m+n)*r) (by omega : 0 < 1+Nat.clog 2 n)
  unfold calls Low.limit
  omega

theorem retry_bound (n : ℕ) (hk : 0 < k) :
    (n:ℝ)*retryLoss (levels n k) ≤ 1/(k:ℝ) := by
  have le : n*k ≤ 2^levels n k := by
    unfold levels
    rw [pow_add,pow_add,pow_one]
    exact Nat.mul_le_mul ((Nat.le_pow_clog (by decide : 1 < 2) n).trans (by omega))
      (Nat.le_pow_clog (by decide) k)
  rw [retryLoss,div_pow,one_pow,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast le

theorem failure (hn : 1 < n) (m : ℕ) (δ : ℝ) (he : 0 < η) :
    let k := confidence n δ
    1/(k:ℝ) + loss n m (Setup.copies n δ η) k (Setup.risk n m δ η) ≤ 1/(n:ℝ)^δ := by
  let k := confidence n δ
  let r := Setup.copies n δ η
  have hk : 0 < k := Nat.two_pow_pos _
  have small : calls n m r k ≤ 3*Plan.samples n m r := by
    have b : calls n m r k ≤ 9*((m+n)*r*(1+Nat.clog 2 n)) :=
      sample_bound (size hn m δ he).2
    have eq : meanBound n m r = 2*((m+n)*r*(1+Nat.clog 2 n)) := by unfold meanBound; ring
    rw [Plan.samples,eq]
    omega
  have le := mul_le_mul_of_nonneg_right
    (show (calls n m r k:ℝ) ≤ 3*Plan.samples n m r by exact_mod_cast small)
    (show 0 ≤ Setup.risk n m δ η from hazard_nn _ _)
  have fine : Plan.samples n m r * Setup.risk n m δ η ≤ 1/(k:ℝ) :=
    small_hazard (pos n δ he) (exponent n δ)
  have target : 6/(k:ℝ) ≤ 1/(n:ℝ)^δ := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 8*(n:ℝ)^δ ≤ k := large hn δ
    linarith [show 0 < (n:ℝ)^δ by positivity]
  refine le_trans ?_ target
  change 1/(k:ℝ) + loss n m r k (Setup.risk n m δ η) ≤ _
  have retry := retry_bound n hk
  unfold loss
  simp only [div_eq_mul_inv] at fine retry ⊢
  linarith

theorem overhead_bound (src : Online.Source) {M l : ℕ}
    (hn : 1 < n) (small : n*l ≤ M) (dim : n ≤ M) :
    overhead src n l ≤ 200*loadFactor src 0*M := by
  have mul := Nat.mul_le_mul_right src.cost small
  unfold overhead unit Tally.unitTime loadFactor
  simp only [Nat.mul_add,Nat.add_mul] at *
  nlinarith

theorem time_bound (kind : Words.Source) (hn : 1 < n) (m : ℕ) (δ : ℝ) (he : 0 < η) :
    let src := device kind n m δ η 1
    budget kind n m δ η + src.cost + Fallback.time n ≤
      6000*loadFactor src 0*((m+n)*Setup.copies n δ η*(1+Nat.clog 2 n)) := by
  let src := device kind n m δ η 1
  let M := (m+n)*Setup.copies n δ η
  let P := buildPlan kind n m δ η
  let l := levels n (confidence n δ)
  let H := 1+Nat.clog 2 n
  let F := loadFactor src 0
  have dim : n ≤ M := (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (pos n δ he))
  have one : 1 ≤ F := by unfold F loadFactor; omega
  obtain ⟨sq,small⟩ := size hn m δ he
  have scans : Low.scale M*l ≤ 12*M := Low.scale_bound sq
  have extra : overhead src n l ≤ 200*F*M := overhead_bound src hn small dim
  have charges := build_charges hn m δ he kind
  have fixed : P.base+src.cost+Fallback.time n ≤ 3000*F*M := charges.fixed
  have unit : P.perDraw+21 ≤ 500*F := charges.unit
  have draws := Nat.mul_le_mul_right (M*H) unit
  have h : M ≤ M*H := Nat.le_mul_of_pos_right _ (by unfold H; omega)
  have u := Nat.mul_le_mul_left F h
  have v := Nat.le_mul_of_pos_left (M*H) one
  change P.base+overhead src n l+(P.perDraw+18)*(4*(M*H)) +
      7*(2*(4*(M*H))+2*Low.scale M*l)+src.cost+Fallback.time n ≤ 6000*F*(M*H)
  rw [Nat.mul_left_comm (P.perDraw+18) 4, Nat.mul_assoc 2 (Low.scale M),
    Nat.mul_assoc 6000]
  rw [Nat.mul_assoc 3000] at fixed
  rw [Nat.mul_assoc 200] at extra
  rw [Nat.add_mul,Nat.mul_assoc 500] at draws
  rw [Nat.add_mul]
  omega

theorem leading_low (hm : n ≤ 2*m) (hd : 1 < δ) (he : 0 < η) (half : η ≤ 1/2) :
    (↑((m+n)*Setup.copies n δ (η/2)*(1+Nat.clog 2 n)):ℝ) ≤ 200000*leading n m δ η := by
  refine (leading_bound hm hd (half_pos he) (by linarith : η/2 ≤ 1/2)).trans_eq ?_
  unfold leading
  rw [div_div_eq_mul_div]
  ring

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot
