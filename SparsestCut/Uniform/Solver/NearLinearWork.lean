import SparsestCut.Uniform.Solver.NearLinearTrial

/-! Simplify the actual step bound, including initialization, all
indirect accesses, and the final acceptance test. -/
namespace UniformCut.RAM
noncomputable section
open MatrixAlgorithms GraphAlgorithms GraphAlgorithms.Elim.Incidence Cslib.GenericRAM GraphAlgorithms.Elim MatrixAlgorithms.SparseFactor Asymptotics
variable {n m k p : ℕ}

def nearWork (n m k p : ℕ) :=
  let h := levels (m+n) k
  (m+n+1) * h^3 * (h+p)

def checkedLimit (n m k p : ℕ) :=
  solveLimit n m (logCopies n k) k p + Machine.overhead n m

theorem allowance_le (n m r k p : ℕ) : allowance n m r p ≤ solveLimit n m r k p := by
  have q : drawAllowance n m r ≤ drawLimit n m r k := by
    unfold drawAllowance drawLimit levels
    rw [mul_assoc 2]
    exact Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)
  unfold allowance solveLimit queryTime Refinement.cost Refinement.stepCost
  dsimp only
  gcongr

private theorem level_le (m n k : ℕ) : levels n k ≤ levels (m+n) k := by
  unfold levels
  have := Nat.clog_mono_right 2 (show n ≤ m+n by omega)
  omega

theorem search_depth (n m k : ℕ) :
    Nat.clog 2 ((m+n)*logCopies n k) ≤ 13 * levels (m+n) k := by
  let h := levels (m+n) k
  have a : m+n ≤ 2^h :=
    (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide)
      (show Nat.clog 2 (m+n) ≤ h by unfold h levels; omega))
  have b : levels n k ≤ 2^h := (level_le m n k).trans Nat.lt_two_pow_self.le
  rw [Nat.clog_le_iff_le_pow (by decide),logCopies]
  refine le_trans (Nat.mul_le_mul a (Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_left b 2))) ?_
  change 2^h * (2^10 * (2^h)^2) ≤ 2^(13*h)
  rw [← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have : 0 < h := levels_pos _ _; omega)

/-- A pointwise bound also valid for no vertices, no edges, or p = 0. -/
theorem checkedLimit_le (n m k p : ℕ) : checkedLimit n m k p ≤ 16000000 * nearWork n m k p := by
  let h := levels (m+n) k
  let N := m+n+1
  let r := logCopies n k
  let T := N*h^3
  have hp : 0 < h := levels_pos _ _
  have h1 : 1 ≤ h := hp
  have nN : n ≤ N := by unfold N; omega
  have mN : m+n ≤ N := Nat.le_succ _
  have h3 : h ≤ h^3 := Nat.le_self_pow (by decide) _
  have nt : N ≤ T := Nat.le_mul_of_pos_right _ (by positivity)
  have nh : n * h ≤ T := Nat.mul_le_mul nN h3
  have ch : 1 + Nat.clog 2 n ≤ h := le_trans (Nat.le_add_right _ _) (level_le m n k)
  have mh : (m+n)*r + 1 ≤ 1025 * (N*h^2) := by
    have base : (m+n)*r ≤ N * (1024*h^2) :=
      Nat.mul_le_mul mN (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (level_le m n k) 2))
    rw [show N * (1024*h^2) = 1024*(N*h^2) by ring] at base
    have : 0 < N*h^2 := Nat.mul_pos (Nat.succ_pos _) (by positivity)
    omega
  have mt : (m+n)*r ≤ 1025*T := by
    have u : N*h^2 ≤ T := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide))
    omega
  have draws : drawLimit n m r k ≤ 8200*T := by
    unfold drawLimit
    calc
      _ ≤ 8 * (1025*(N*h^2)) * h := Nat.mul_le_mul (Nat.mul_le_mul_left _ mh) (level_le m n k)
      _ = _ := by unfold T; ring
  have fixed : Machine.fixed n m r ≤ 200000*T := by
    have pc : n*Nat.clog 2 n ≤ T :=
      (Nat.mul_le_mul_left n (show Nat.clog 2 n ≤ h by omega)).trans nh
    unfold Machine.fixed Machine.initTime Pool.Machine.fee
    ring_nf at mt pc ⊢
    unfold N at nt
    omega
  have search : rate ((m+n)*r) + 109 ≤ 1200*h := by
    have dep : Nat.clog 2 ((m+n)*r) ≤ 13*h := search_depth _ _ _
    unfold rate
    omega
  have setup : (rate ((m+n)*r) + 109)*drawLimit n m r k ≤ 9840000*(T*h) :=
    (Nat.mul_le_mul search draws).trans_eq (by ring)
  have query : queryTime n m (drawLimit n m r k) p ≤ 43*T + 1200000*(T*p) := by
    unfold N at nt
    have b : 58*n+38*m+34*drawLimit n m r k+77 ≤ 300000*T := by omega
    have cost := Nat.mul_le_mul_left (4*p) b
    rw [show 4*p*(300000*T) = 1200000*(T*p) by ring] at cost
    unfold queryTime Refinement.cost Refinement.stepCost
    omega
  have chk : Machine.overhead n m ≤ 110*T := by rw [checkTime_eq]; unfold N at nt; omega
  have t : T ≤ T*h := Nat.le_mul_of_pos_right _ hp
  change Machine.fixed n m r + (rate ((m+n)*r) + 109)*drawLimit n m r k +
    queryTime n m (drawLimit n m r k) p + Machine.overhead n m ≤ 16000000 * (T*(h+p))
  rw [Nat.mul_add T]
  omega

theorem near_bigO {ι : Type} (f : Filter ι) (n m k p : ι → ℕ) :
    (fun i => (checkedLimit (n i) (m i) (k i) (p i) : ℝ)) =O[f]
      (fun i => (nearWork (n i) (m i) (k i) (p i) : ℝ)) :=
  by
    apply IsBigO.of_bound (16000000 : ℝ)
    filter_upwards with i
    simp only [Real.norm_natCast]
    exact_mod_cast checkedLimit_le (n i) (m i) (k i) (p i)

theorem expected_near (G : GraphAlgorithms.Graph n m) (d rhs : Vec n) (pos : ∀ i, 0 < d i)
    (B : Bins) (τ : ℝ) {w : ℕ}
    (hw : Cslib.WordRAM.logWidth 12 (Machine.scale n m (logCopies n k) p) ≤ w) :
    ∃ steps : Supply (n+1) ((m+n)*logCopies n k) → ℕ,
      (∀ u, Returns (Machine.request G d pos (logCopies_pos n k) rhs p u) τ w (steps u)) ∧
      trial B G d pos (logCopies_pos n k) (fun u => (steps u : ℝ)) ≤
        16000000 * (nearWork n m k p : ℝ) := by
  obtain ⟨steps,run,avg⟩ := expected_checked G B pos (logCopies_pos n k) rhs τ hw
  refine ⟨steps,run,avg.trans ?_⟩
  have le := (Nat.add_le_add_right (allowance_le n m (logCopies n k) k p)
    (Machine.overhead n m)).trans (checkedLimit_le n m k p)
  exact_mod_cast le

end
end UniformCut.RAM
