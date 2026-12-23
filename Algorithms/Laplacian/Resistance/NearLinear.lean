import Algorithms.Laplacian.Resistance.Resident

/-! Total cost of constructing a queryable table, including the compiler,
the two fair-bit generators and the final halt. The ratio of positive
edge weights enters the time bound only through a logarithm. -/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance.Resident
open MatrixAlgorithms RAMLib Elim Request
variable {n m K Y : ℕ}

theorem count_bounds (n m K : ℕ) (hy : 0 < Y) :
    128 ≤ rows (n^2) K Y ∧ rows (n^2) K Y ≤ 256*levels (m+n) K*Y^2 := by
  have q : Nat.clog 2 (n^2) ≤ Nat.clog 2 (m+n)*2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_mul]
    exact Nat.pow_le_pow_left ((Nat.le_add_left ..).trans (Nat.le_pow_clog (by decide) _)) _
  have l := levels_pos (n^2) K
  exact ⟨(Nat.le_mul_of_pos_right 128 l).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hy)),
    Nat.mul_le_mul_right _ (by unfold levels; omega)⟩

def workload (n m K Y W : ℕ) :=
  let l := levels (m+n) K
  (m+n+1)*l^4*Y^2*(l+Nat.clog 2 Y) + m*Nat.clog 2 (32*W*Y)

theorem refinements (W Y : ℕ) :
    prepareBits W (1/Y) = Nat.clog 2 (32*W*Y) := by
  unfold prepareBits
  rw [one_div,div_inv_eq_mul]
  have eq : (32:ℝ)*W*Y = ((32*W*Y:ℕ):ℝ) := by push_cast; rfl
  rw [eq,Nat.ceil_natCast]

theorem work (n m K W : ℕ) (hy : 0 < Y) :
    near n m (rows (n^2) K Y) K Y W (1/Y) ≤ 1025*workload n m K Y W := by
  let l := levels (m+n) K
  let b := l+Nat.clog 2 Y
  have pos : 1 ≤ l := levels_pos ..
  have solve : bits m Y+1 ≤ 4*b := by
    have := Nat.clog_monotone 2 (Nat.le_add_right m n)
    unfold bits b l levels
    omega
  have step := Nat.mul_le_mul (count_bounds n m K hy).2 solve
  change _ ≤ 256*l*Y^2*(4*b) at step
  rw [show 256*l*Y^2*(4*b) = 1024*(l*Y^2*b) by ring] at step
  have hold : l ≤ l*Y^2*b :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos hy)).trans
      (Nat.le_mul_of_pos_right _ (by unfold b; omega))
  have total : l + rows (n^2) K Y*(bits m Y+1) ≤ 1025*(l*Y^2*b) := by omega
  have paid := Nat.mul_le_mul_left ((m+n+1)*l^3) total
  rw [show (m+n+1)*l^3*(1025*(l*Y^2*b)) = 1025*((m+n+1)*l^4*Y^2*b) by ring] at paid
  rw [near,refinements]
  change (m+n+1)*l^3*(l+rows (n^2) K Y*(bits m Y+1)) + m*Nat.clog 2 (32*W*Y) ≤
    1025*((m+n+1)*l^4*Y^2*b + m*Nat.clog 2 (32*W*Y))
  omega

theorem clock_bound (i literals setup : ℕ) (d : Dimensions) (W : ℕ) (hy : 0 < d.Y) :
    Driver.cachedTime d i literals (d.fuel W) setup + 9 ≤
      setup+21+literals*Parameters.time d.size i+82000000000*workload d.n d.m d.K d.Y W := by
  have family := d.fuel_le W
  have estimate := work d.n d.m d.K W hy
  change near d.n d.m d.count d.K d.Y W d.tolerance ≤ _ at estimate
  unfold Driver.cachedTime
  omega

theorem usable {k r w : ℕ} {le : 32 ≤ k} {G : Graph n m} {h : G.PositiveConnected}
    {ε η : ℝ} (enough : 128 ≤ r) (small : ε ≤ η) (x : Online.Flat.Exit k)
    (valid : observe le (returned h r w ε) x) :
    x.1 = x.2.regs (bank le 23) ∧ Ready le h r w η x.2 := by
  obtain ⟨_,A,table,ok⟩ := of_returned enough valid
  obtain ⟨_,eq,_⟩ := valid
  exact ⟨eq,enough,A,table,fun u v =>
    (ok u v).trans (mul_le_mul_of_nonneg_right small (value_nonneg h u v))⟩

/-- One fixed preprocessor, reusable with the fixed read-only query
program in `Resident.run`. Its time, workspace and bit usage include
setup, and the failure bound covers all pairs simultaneously. -/
theorem near_linear : ∃ (i literals : ℕ) (le : 32 ≤ 56+literals+i)
    (prog : Online.Flat.Program (56+literals+i)) (D : ℕ),
    ∀ {n m K Y : ℕ} (G : Graph n m) (h : G.PositiveConnected), 0 < K → 0 < Y →
      let d : Dimensions := ⟨n,m,K,Y⟩
      let w := Parameters.width d.size D
      ∃ T, Checked prog w T G K Y
        (fun x => x.1 = x.2.regs (bank le 23) ∧ Ready le h d.count w d.tolerance x.2) (5/K) ∧
        T+9 ≤ 36+literals*Parameters.time d.size i+82000000000*workload n m K Y (spread G) ∧
        d.count ≤ 256*levels (m+n) K*Y^2 ∧
        BitBudget prog w (request G K Y) d := by
  obtain ⟨i,literals,le,prog,D,run⟩ := verified
  refine ⟨i,literals,le,prog,D,?_⟩
  intro n m K Y G h hk hy
  let d : Dimensions := ⟨n,m,K,Y⟩
  have bounds := count_bounds n m K hy
  obtain ⟨ok,bits⟩ := run G h hk hy
  exact ⟨_,CheckedOn.mono ok (usable bounds.1 le_rfl) le_rfl,
    clock_bound i literals 15 d (spread G) hy,bounds.2,bits⟩

end GraphAlgorithms.Graph.Resistance.Resident
