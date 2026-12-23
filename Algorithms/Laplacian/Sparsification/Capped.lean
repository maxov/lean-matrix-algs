import Algorithms.Laplacian.Sparsification.AllGraphs

/-! When accuracy alone would force a large sample, the program returns
the input instead. This caps all three random tables and the full solver
work by bounds independent of inverse accuracy. Reading tolerances and
evaluating the parameter literals are charged separately. -/
noncomputable section
namespace GraphAlgorithms.Graph.Sparsification.Machine.General
open MatrixAlgorithms GraphAlgorithms.Elim Resistance Augmentation
variable {n m K Y W : ℕ}

def height (n m K : ℕ) := levels (m+n+(n+1)) K

def bitCap (n m K : ℕ) := 700516 * ((m+n+(n+1)+1)*height n m K^4)

def workCap (n m K W : ℕ) :=
  (m+n+(n+1)+1)*(17*height n m K^5 + Nat.clog 2 W)

private theorem ceilings (n m K : ℕ) :
    m+n+(n+1) ≤ 2^height n m K ∧ K ≤ 2^height n m K ∧
    levels (m+n) K ≤ height n m K := by
  have h := Nat.clog_monotone 2 (Nat.le_add_right (m+n) (n+1))
  unfold height levels
  exact ⟨(Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (by omega)),
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (by omega)),by omega⟩

private theorem ticketCap {k : ℕ} (hk : k < m) (n K : ℕ) :
    drawBits (m+n) k K ≤ 4*height n m K := by
  let l := height n m K
  have one : 1 ≤ l := levels_pos ..
  obtain ⟨size,key,_⟩ := ceilings n m K
  have edges : m+n ≤ 2^l := (Nat.le_add_right ..).trans size
  have count : k ≤ 2^l := hk.le.trans ((Nat.le_add_right ..).trans edges)
  apply Nat.clog_le_of_le_pow
  calc
    _ ≤ 2^l * 2^l * 2^l * 2^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) one) edges) count) key
    _ = _ := by rw [← pow_add,← pow_add,← pow_add,show l+l+l+l = 4*l by omega]

theorem bits_le (d : Dimensions) : bits d ≤ bitCap d.n d.m d.K := by
  rcases d with ⟨n,m,K,Y⟩
  let k := draws (n+1) (m+n) K (2*Y)
  let l := height n m K
  let H := m+n+(n+1)+1
  have pos : 1 ≤ l := levels_pos ..
  have hl : l ≤ l^4 := by simpa using Nat.pow_le_pow_right pos (by decide : 1 ≤ 4)
  have hr : probes (m+n) K ≤ 512*l := by
    have le : levels (m+n) K ≤ l := (ceilings n m K).2.2
    unfold probes rows
    omega
  unfold bits
  split
  next use =>
    have hk : k < m := use
    have source := bitCount_le (n+1) (m+n) (probes (m+n) K) K
    have total : bitCount (n+1) (m+n) (probes (m+n) K) K + drawBits (m+n) k K*k ≤
        700000*(H*l^3*l) + 512*l^4*H + 4*l^4*H :=
      Nat.add_le_add (source.trans (Nat.add_le_add_left
        (Nat.mul_le_mul (hr.trans (Nat.mul_le_mul_left _ hl)) (by unfold H; omega)) _))
        (Nat.mul_le_mul ((ticketCap hk n K).trans (Nat.mul_le_mul_left _ hl)) (by unfold H; omega))
    exact total.trans_eq (show _ = 700516 * (H*l^4) by ring)
  exact Nat.zero_le _

private theorem sampling_limits (hn : 0 < n)
    (save : draws (n+1) (m+n) K (2*Y) < m) :
    (n+1)*(2*Y)^2 ≤ 2*m ∧ 2*Y ≤ m := by
  have lo : 1 ≤ 48*levels (m+n) K := Nat.mul_pos (by decide) (levels_pos ..)
  rw [draws,Nat.add_sub_cancel,Nat.mul_assoc] at save
  have small := (Nat.le_mul_of_pos_left _ lo).trans save.le
  have h := (Nat.le_mul_of_pos_left _ hn).trans small
  rw [Nat.add_mul,one_mul]
  have : 2*Y ≤ (2*Y)^2 := by nlinarith [Nat.le_mul_self (2*Y)]
  omega

private theorem root_bits (Y W : ℕ) (bound : 2*Y ≤ m) (n K : ℕ) :
    prepareBits ((factor n m Y * W : ℕ) : ℝ) (1/2) ≤
      12*height n m K + Nat.clog 2 W := by
  let l := height n m K
  have lpos : 1 ≤ l := levels_pos ..
  have size : m+n+(n+1) ≤ 2^l := (ceilings n m K).1
  unfold prepareBits
  rw [show 32*((factor n m Y * W : ℕ) : ℝ)/(1/2) =
    ((64*(factor n m Y*W) : ℕ) : ℝ) by push_cast; ring, Nat.ceil_natCast]
  apply Nat.clog_le_of_le_pow
  calc
    _ = 2^9*Y*(n+1)*(m+1)*W := by unfold factor; ring
    _ ≤ 2^9*2^l*2^l*2^l*2^(Nat.clog 2 W) := by
      have hw := Nat.le_pow_clog (by decide : 1 < 2) W
      gcongr <;> omega
    _ = 2^(9+l+l+l+Nat.clog 2 W) := by simp only [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold l at *; omega)

private theorem overhead_le (W : ℕ) (hn : 0 < n)
    (save : draws (n+1) (m+n) K (2*Y) < m) :
    overhead ⟨n,m,K,Y⟩ (factor n m Y * W : ℕ) ≤ workCap n m K W := by
  let l := height n m K
  let H := m+n+(n+1)+1
  have pos : 1 ≤ l := levels_pos ..
  have le : l ≤ l^5 := by simpa using Nat.pow_le_pow_right pos (by decide : 1 ≤ 5)
  have le2 : l^2 ≤ l^5 := Nat.pow_le_pow_right pos (by decide)
  obtain ⟨output,limit⟩ := sampling_limits hn save
  have log : Nat.clog 2 (2*Y) ≤ l := Nat.clog_le_of_le_pow
    (limit.trans (show m ≤ m+n+(n+1) by omega |>.trans (ceilings n m K).1))
  have last : (n+1)*l*(2*Y)^2*(l+Nat.clog 2 (2*Y)) ≤ 4*(H*l^5) := by
    rw [Nat.mul_right_comm (n+1)]
    calc
      _ ≤ 2*H*l*(2*l) := by
        exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (output.trans (by unfold H; omega))) (by omega)
      _ = 4*(H*l^2) := by ring
      _ ≤ _ := by gcongr
  have prep : (m+n)*prepareBits ((factor n m Y * W : ℕ) : ℝ) (1/2) ≤
      H*(12*l^5+Nat.clog 2 W) :=
    Nat.mul_le_mul (by unfold H; omega)
      ((root_bits Y W limit n K).trans (Nat.add_le_add (Nat.mul_le_mul_left _ le) le_rfl))
  change H*l^5+(m+n)*prepareBits ((factor n m Y*W : ℕ) : ℝ) (1/2) +
    (n+1)*l*(2*Y)^2*(l+Nat.clog 2 (2*Y)) ≤ H*(17*l^5+Nat.clog 2 W)
  exact (Nat.add_le_add (Nat.add_le_add le_rfl prep) last).trans_eq (by ring)

theorem capped_fuel (d : Dimensions) (G : Graph d.n d.m) :
    fuel d (scale G d.Y) + 25 ≤
      165000002000 * min (overhead d (scale G d.Y)) (workCap d.n d.m d.K (Request.spread G)) := by
  rw [mul_min_of_nonneg _ _ (Nat.zero_le _)]
  have h := total_fuel d (scale G d.Y)
  refine le_min h ?_
  by_cases save : (expanded d).requested < d.m
  · have hn : 0 < d.n := Nat.zero_lt_of_lt (G.src ⟨0,Nat.zero_lt_of_lt save⟩).isLt
    exact h.trans (Nat.mul_le_mul_left _ (overhead_le (Request.spread G) hn
      (Y := d.Y) (K := d.K) (m := d.m) save))
  rw [fuel,ite_eq_right save]
  have pos : 0 < height d.n d.m d.K := levels_pos ..
  have large : 0 < workCap d.n d.m d.K (Request.spread G) := by
    unfold workCap
    positivity
  omega

end GraphAlgorithms.Graph.Sparsification.Machine.General
