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

theorem clock_bound (i : ℕ) (d : Dimensions) (W : ℕ) (hy : 0 < d.Y) :
    Driver.clock d i (d.fuel W) + 9 ≤
      Parameters.time d.size i * (83000000000 * workload d.n d.m d.K d.Y W) := by
  let a := Parameters.time d.size i
  let b := workload d.n d.m d.K d.Y W
  have hp : 1 ≤ a := Parameters.one_le_time
  have big : 1 ≤ b := by
    have h := levels_pos (d.m+d.n) d.K
    unfold b workload
    dsimp only
    apply Nat.le_trans _ (Nat.le_add_right ..)
    change 0 < _
    positivity
  have le := (d.clock_le W i).trans
    (Nat.mul_le_mul_left (80000028*a) (work d.n d.m d.K W hy))
  change _ ≤ 80000028*a*(1025*b) at le
  rw [show 80000028*a*(1025*b) = 82000028700*(a*b) by ring] at le
  have paid : 1 ≤ a*b := Nat.mul_pos hp big
  change _ ≤ a*(83000000000*b)
  rw [Nat.mul_left_comm a]
  omega

/-- One fixed preprocessor, reusable with the fixed read-only query
program in `Resident.run`. Its time, workspace and bit usage include
setup, and the failure bound covers all pairs simultaneously. -/
theorem near_linear : ∃ (k : ℕ) (le : 32 ≤ k) (prog : Online.Flat.Program k) (D i : ℕ),
    ∀ {n m K Y : ℕ} (G : Graph n m) (h : G.PositiveConnected), 0 < K → 0 < Y →
      let d : Dimensions := ⟨n,m,K,Y⟩
      let w := Parameters.width (d.scale (spread G)) D
      ∃ T, Checked prog w T G K Y
        (fun x => x.1 = x.2.regs (bank le 23) ∧ Ready le h d.count w d.tolerance x.2) (5/K) ∧
        T+9 ≤ Parameters.time d.size i * (83000000000 * workload n m K Y (spread G)) ∧
        d.count ≤ 256*levels (m+n) K*Y^2 := by
  obtain ⟨k,le,prog,D,i,run⟩ := verified
  refine ⟨k,le,prog,D,i,?_⟩
  intro n m K Y G h hk hy
  let d : Dimensions := ⟨n,m,K,Y⟩
  have bounds := count_bounds n m K hy
  obtain ⟨wide,size,fit,space,bits,calls,time,event⟩ := run G h hk hy
  refine ⟨_,⟨wide,size,fit,space,bits,calls,time,?_⟩,clock_bound i d (spread G) hy,bounds.2⟩
  refine (Cslib.ProbComp.expectReal_mono_on_support ?_).trans event
  intro z _
  cases z.result with
  | none => exact le_rfl
  | some x =>
    have ok : ∀ w, observe le (returned h d.count w d.tolerance) x →
        x.1 = x.2.regs (bank le 23) ∧ Ready le h d.count w d.tolerance x.2 := by
      intro w valid
      have ready := of_returned bounds.1 valid
      obtain ⟨_,eq,_⟩ := valid
      exact ⟨eq,ready⟩
    simp only [Option.elim_some,Random.miss]
    split_ifs <;> norm_num
    rename_i bad valid
    exact bad (ok _ valid)

end GraphAlgorithms.Graph.Resistance.Resident
