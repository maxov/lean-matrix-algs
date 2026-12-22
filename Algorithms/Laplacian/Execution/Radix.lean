import Algorithms.Laplacian.Execution.Guarantee
import Algorithms.Laplacian.Variants.Shifted.Cost

/-! Size the independent digits so the probability of requiring any
continuation before the deadline costs at most one unit of confidence. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact
open RAMLib RAMLib.Online
noncomputable section

def digits (M K : ℕ) := 10+K+3*Nat.clog 2 (M+1)

theorem radix_lower (M K : ℕ) : 1024*2^K*(M+1)^3 ≤ 2^digits M K := by
  rw [digits,pow_add,pow_add, mul_comm 3, pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)

def hazard (M K : ℕ) : ℝ := 2*↑(M+1:ℕ)/(↑(2^digits M K:ℕ):ℝ)

variable {n m r M K p w : ℕ} {src : Online.Source}

theorem hazard_nn (M K : ℕ) : 0 ≤ hazard M K := by unfold hazard; positivity

theorem sample_count (hr : 0 < r) :
    Plan.samples n m r ≤ 5*((m+n)*r+1)^2 := by
  let N := (m+n)*r
  have h : n ≤ N := (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ hr)
  have l : Nat.clog 2 n ≤ N := (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)).trans h
  have le := Nat.mul_le_mul_left N (Nat.add_le_add_left l 1)
  unfold Plan.samples meanBound
  rw [mul_assoc 2 (m+n)]
  change n+2*(2*N*(1+Nat.clog 2 n)) ≤ 5*(N+1)^2
  nlinarith

theorem small_hazard (hr : 0 < r) (K : ℕ) :
    Plan.samples n m r * hazard ((m+n)*r) K ≤ 1/(↑(2^K:ℕ):ℝ) := by
  let M := (m+n)*r
  have b : Plan.samples n m r * (2*(M+1))*2^K ≤ 2^digits M K := by
    refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (sample_count hr))) ?_
    refine le_trans ?_ (radix_lower M K)
    change 5*(M+1)^2*(2*(M+1))*2^K ≤ _
    rw [show 5*(M+1)^2*(2*(M+1))*2^K = 10*2^K*(M+1)^3 by ring]
    gcongr; norm_num
  unfold hazard
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast b

theorem range (hn : n ≤ M) (bits : src.bits = digits M K)
    (fit : 2^src.bits*M < 2^src.width) : Space src (n+1) M (hazard M K) := by
  have h : 1024*(M+1)^2 ≤ 2^src.bits := by
    rw [bits]
    exact (Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos K))
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 2 ≤ 3))).trans (radix_lower M K)
  have uni (d : ℕ) (hd : d ≤ M+1) : (d:ℝ)/(↑(2^src.bits:ℕ):ℝ) ≤ hazard M K := by
    rw [bits,hazard]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show d ≤ 2*(M+1) by omega)) (by positivity)
  refine ⟨?_,by nlinarith,fun d hd => uni d (by omega)⟩
  intro d hd
  have h' := (Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_left (Nat.succ_le_succ hd) 2)).trans h
  refine ⟨⟨by nlinarith,?_⟩,by nlinarith,(Nat.mul_le_mul_left _ hd).trans_lt fit,?_,uni d (by omega)⟩
  · unfold Weighted.retryCost
    nlinarith
  rw [Weighted.loss,bits,hazard,← mul_div_assoc,mul_comm _ (2:ℝ)]
  gcongr
  omega

def width (n m r p B : ℕ) := Cslib.WordRAM.logWidth 12 (scale n m r p+2^B)

theorem width_bounds (n m r p B : ℕ) :
    let w := width n m r p B
    Cslib.WordRAM.logWidth 12 (scale n m r p) ≤ w ∧
    Cslib.WordRAM.logWidth 8 (volume n m r) ≤ w ∧
    2^B < 2^w ∧ 2^B*((m+n)*r) < 2^w ∧ 5+n < 2^w ∧ 4096 ≤ 2^w := by
  let u := scale n m r p+2^B
  let w := width n m r p B
  have le : volume n m r ≤ scale n m r p := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have high : Cslib.WordRAM.logWidth 12 (scale n m r p) ≤ w :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log_mono_right (Nat.le_add_right _ _)))
  have low : Cslib.WordRAM.logWidth 8 (volume n m r) ≤ w :=
    (Nat.mul_le_mul (by decide : 8 ≤ 12) (Nat.succ_le_succ (Nat.log_mono_right le))).trans high
  have hi := MatrixAlgorithms.Elimination.square_space (show Cslib.WordRAM.logWidth 8 u ≤ w from
    Nat.mul_le_mul_right _ (by decide : 8 ≤ 12))
  change 64*(u+1)^2 ≤ 2^w at hi
  rw [show (u+1)^2 = u*u+2*u+1 by ring] at hi
  have positive := Nat.two_pow_pos B
  have size : 2^B ≤ u := Nat.le_add_left _ _
  have sml : (m+n)*r ≤ u ∧ n ≤ u := by
    have : (m+n)*r ≤ (n+1)*((m+n)*r) := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    unfold volume at le
    unfold u
    constructor <;> omega
  have := Nat.mul_le_mul size sml.1
  have big : 12 ≤ w := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  refine ⟨high,low,?_,?_,?_,Nat.pow_le_pow_right (by decide : 0 < 2) big⟩
  all_goals unfold w at hi; omega

def source (kind : Words.Source) (n m r p K : ℕ) : Online.Source :=
  let B := digits ((m+n)*r) K
  ⟨kind,width n m r p B,B,(width_bounds n m r p B).2.2.1⟩

theorem source_spec (kind : Words.Source) (n m p K : ℕ) (hr : 0 < r) :
    let s := source kind n m r p K
    Cslib.WordRAM.logWidth 12 (scale n m r p) ≤ s.width ∧
    Cslib.WordRAM.logWidth 8 (volume n m r) ≤ s.width ∧
    Space s (n+1) ((m+n)*r) (hazard ((m+n)*r) K) ∧
    Fallback.Fits s n ∧ 4096 ≤ 2^s.width := by
  obtain ⟨a,b,_,c,d,e⟩ := width_bounds n m r p (digits ((m+n)*r) K)
  exact ⟨a,b,range ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ hr)) rfl c,
    ⟨d,lt_of_lt_of_le (by decide) e⟩,e⟩

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact
