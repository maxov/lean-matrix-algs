import Algorithms.Laplacian.Variants.Shifted.Work
import Algorithms.Laplacian.Elimination.Theory.DrawTail

/-! Shared polynomial-logarithmic bound for the sampled programs. -/
namespace GraphAlgorithms.Elim.Incidence.Machine
noncomputable section
open MatrixAlgorithms

def nearWork (n m k p : ℕ) :=
  let h := levels (m+n) k
  (m+n+1) * h^3 * (h+p)

def workLimit (n m k p : ℕ) :=
  let r := logCopies n k
  let q := drawLimit n m r k
  fixed n m r + (rate ((m+n)*r) + 109)*q + (Refinement.cost n m q p + 1) + overhead n m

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
theorem workLimit_le (n m k p : ℕ) : workLimit n m k p ≤ 16000000 * nearWork n m k p := by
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
  have query : (Refinement.cost n m (drawLimit n m r k) p + 1) ≤ 43*T + 1200000*(T*p) := by
    unfold N at nt
    have b : 58*n+38*m+34*drawLimit n m r k+77 ≤ 300000*T := by omega
    have cost := Nat.mul_le_mul_left (4*p) b
    rw [show 4*p*(300000*T) = 1200000*(T*p) by ring] at cost
    unfold Refinement.cost Refinement.stepCost
    omega
  have chk : Machine.overhead n m ≤ 110*T := by unfold Machine.overhead Refinement.checkTime; unfold N at nt; omega
  have t : T ≤ T*h := Nat.le_mul_of_pos_right _ hp
  change Machine.fixed n m r + (rate ((m+n)*r) + 109)*drawLimit n m r k +
    (Refinement.cost n m (drawLimit n m r k) p + 1) + Machine.overhead n m ≤ 16000000 * (T*(h+p))
  rw [Nat.mul_add T]
  omega

end
end GraphAlgorithms.Elim.Incidence.Machine
